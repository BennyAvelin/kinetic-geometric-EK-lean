/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffApproximation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBoundsAdmissibleTest
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Global Lions chain identity -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Cauchy

private def lionsGlobalChainCutoffProfile (s : ℝ) : ℝ :=
  1 - Real.smoothTransition (s - 1)

private theorem lionsGlobalChainCutoffProfileData :
    ContDiff ℝ ∞ lionsGlobalChainCutoffProfile ∧
    Antitone lionsGlobalChainCutoffProfile ∧
    (∀ s, 0 ≤ s → 0 ≤ lionsGlobalChainCutoffProfile s ∧
      lionsGlobalChainCutoffProfile s ≤ 1) ∧
    (∀ s, s ∈ Icc (0 : ℝ) 1 → lionsGlobalChainCutoffProfile s = 1) ∧
    (∀ s, 2 ≤ s → lionsGlobalChainCutoffProfile s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun s : ℝ => 1 - Real.smoothTransition (s - 1))
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const))
  · intro a b hab
    simp only [lionsGlobalChainCutoffProfile]
    have h := Real.smoothTransition.monotone (sub_le_sub_right hab 1)
    linarith
  · intro s hs
    constructor
    · dsimp [lionsGlobalChainCutoffProfile]
      linarith [Real.smoothTransition.le_one (s - 1)]
    · dsimp [lionsGlobalChainCutoffProfile]
      linarith [Real.smoothTransition.nonneg (s - 1)]
  · intro s hs
    have hs' : s - 1 ≤ 0 := by linarith [hs.2]
    simp [lionsGlobalChainCutoffProfile, Real.smoothTransition.zero_of_nonpos hs']
  · intro s hs
    have hs' : 1 ≤ s - 1 := by linarith
    simp [lionsGlobalChainCutoffProfile, Real.smoothTransition.one_of_one_le hs']

private noncomputable def lionsGlobalChainPotentialMollifier {d : ℕ} : Pos d → ℝ :=
  (⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : Pos d)).normed volume

private theorem lionsGlobalChainPotentialMollifierData {d : ℕ} :
    ContDiff ℝ ∞ (lionsGlobalChainPotentialMollifier (d := d)) ∧
    HasCompactSupport (lionsGlobalChainPotentialMollifier (d := d)) ∧
    (∀ q : Pos d, 0 ≤ lionsGlobalChainPotentialMollifier (d := d) q) ∧
    (∀ q : Pos d, lionsGlobalChainPotentialMollifier (d := d) (-q) =
      lionsGlobalChainPotentialMollifier (d := d) q) ∧
    ∫ q, lionsGlobalChainPotentialMollifier (d := d) q ∂volume = 1 := by
  let b : ContDiffBump (0 : Pos d) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  refine ⟨b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    b.normed_neg, b.integral_normed⟩

private theorem lionsGlobalChainBetaPrimeLipschitz {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    LipschitzOnWith 1 (deriv β) Set.univ := by
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖deriv (deriv β) x‖₊ ≤ (1 : ℝ≥0) := by
    intro x _
    apply NNReal.coe_le_coe.mp
    change ‖deriv (deriv β) x‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hβ'' x).1], (hβ'' x).2⟩
  exact Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ => hβ.differentiable_deriv_two.differentiableAt)
    hbound convex_univ

private theorem lionsGlobalChainBetaPrimeBound {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |deriv β x| ≤ |x| := by
  have h := (lionsGlobalChainBetaPrimeLipschitz hβ hβ'').dist_le_mul
    x (by simp) 0 (by simp)
  simpa [Real.dist_eq, hβ'0] using h

set_option linter.style.haveILetI false in
private theorem lionsGlobalChainIntegrability {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (G : ℝ × Phase d → Pos d)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ0 : β 0 = 0)
    (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x => β (u t x)) (GKEK.gibbs U ε) ∧
        Integrable (fun x => β (f x)) (GKEK.gibbs U ε)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x => deriv β (u t x) * r (t, x)) (GKEK.gibbs U ε) ∧
        Integrable (fun x => deriv (deriv β) (u t x) * ‖G (t, x)‖ ^ 2)
          (GKEK.gibbs U ε)) ∧
    Integrable (fun z => β (Function.uncurry u z))
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
    Integrable (fun z => deriv β (Function.uncurry u z) * r z)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
    Integrable (fun z => deriv (deriv β) (Function.uncurry u z) * ‖G z‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μx : Measure (Phase d) := GKEK.gibbs U ε
  let μ : Measure (ℝ × Phase d) := μt.prod μx
  letI instLionsGlobalChainGibbsSFinite : SFinite μx := by
    change SFinite (GKEK.gibbs U ε)
    rw [GKEK.gibbs]
    infer_instance
  obtain ⟨G₀, hu, _hG₀mem, _hG₀⟩ := hgraph
  have hβcontinuous : Continuous β := hβ.continuous
  have hβ'continuous : Continuous (deriv β) := by
    simpa [iteratedDeriv_succ] using hβ.continuous_iteratedDeriv 1 (by norm_num)
  have hβ''continuous : Continuous (deriv (deriv β)) := by
    simpa [iteratedDeriv_succ] using hβ.continuous_iteratedDeriv 2 (by norm_num)
  have hβuMeas : AEStronglyMeasurable (fun z => β (Function.uncurry u z)) μ :=
    hβcontinuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have huSq : Integrable (fun z => ‖Function.uncurry u z‖ ^ 2) μ := by
    simpa using hu.integrable_norm_rpow (by norm_num) (by norm_num)
  have hβuBound : ∀ᵐ z ∂μ,
      ‖β (Function.uncurry u z)‖ ≤ ‖Function.uncurry u z‖ ^ 2 := by
    filter_upwards [] with z
    have h := lionsLocalChainBetaDifference hβ hβ'0 hβ''
      (Function.uncurry u z) 0
    have h' : |β (Function.uncurry u z)| ≤
        |Function.uncurry u z| * |Function.uncurry u z| := by
      simpa [hβ0] using h
    calc
      ‖β (Function.uncurry u z)‖ = |β (Function.uncurry u z)| := Real.norm_eq_abs _
      _ ≤ |Function.uncurry u z| * |Function.uncurry u z| := h'
      _ = ‖Function.uncurry u z‖ ^ 2 := by
        rw [← pow_two, Real.norm_eq_abs]
  have hβu : Integrable (fun z => β (Function.uncurry u z)) μ :=
    huSq.mono' hβuMeas hβuBound
  have hβfMeas : AEStronglyMeasurable (fun x => β (f x)) μx :=
    hβcontinuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hfSq : Integrable (fun x => ‖f x‖ ^ 2) μx := by
    simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have hβfBound : ∀ᵐ x ∂μx, ‖β (f x)‖ ≤ ‖f x‖ ^ 2 := by
    filter_upwards [] with x
    have h := lionsLocalChainBetaDifference hβ hβ'0 hβ'' (f x) 0
    have h' : |β (f x)| ≤ |f x| * |f x| := by simpa [hβ0] using h
    calc
      ‖β (f x)‖ = |β (f x)| := Real.norm_eq_abs _
      _ ≤ |f x| * |f x| := h'
      _ = ‖f x‖ ^ 2 := by rw [← pow_two, Real.norm_eq_abs]
  have hβf : Integrable (fun x => β (f x)) μx := hfSq.mono' hβfMeas hβfBound
  have hβ'uMeas : AEStronglyMeasurable
      (fun z => deriv β (Function.uncurry u z)) μ :=
    hβ'continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hβ'u : MemLp (fun z => deriv β (Function.uncurry u z)) 2 μ := by
    apply hu.of_le hβ'uMeas
    filter_upwards [] with z
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact lionsGlobalChainBetaPrimeBound hβ hβ'0 hβ'' (Function.uncurry u z)
  have hsource : Integrable
      (fun z => deriv β (Function.uncurry u z) * r z) μ := hβ'u.integrable_mul hr
  have hGsq : Integrable (fun z => ‖G z‖ ^ 2) μ := by
    simpa using hGmem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hDmeas : AEStronglyMeasurable
      (fun z => deriv (deriv β) (Function.uncurry u z) * ‖G z‖ ^ 2) μ := by
    exact (hβ''continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
      ((hGmem.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable)
  have hDbound : ∀ᵐ z ∂μ,
      ‖deriv (deriv β) (Function.uncurry u z) * ‖G z‖ ^ 2‖ ≤ ‖G z‖ ^ 2 := by
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul]
    have hc : |deriv (deriv β) (Function.uncurry u z)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hβ'' (Function.uncurry u z)).1],
        (hβ'' (Function.uncurry u z)).2⟩
    have hsq : 0 ≤ ‖G z‖ ^ 2 := sq_nonneg _
    rw [abs_of_nonneg hsq]
    calc
      |deriv (deriv β) (Function.uncurry u z)| * ‖G z‖ ^ 2 ≤
          1 * ‖G z‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right hc hsq
      _ = ‖G z‖ ^ 2 := by rw [one_mul]
  have hdiss : Integrable
      (fun z => deriv (deriv β) (Function.uncurry u z) * ‖G z‖ ^ 2) μ :=
    hGsq.mono' hDmeas hDbound
  have hβuSlices : ∀ᵐ t ∂μt,
      Integrable (fun x => β (u t x)) μx := by
    filter_upwards [hβu.prod_right_ae] with t ht
    exact ht
  have hsourceSlices : ∀ᵐ t ∂μt,
      Integrable (fun x => deriv β (u t x) * r (t, x)) μx := by
    filter_upwards [hsource.prod_right_ae] with t ht
    exact ht
  have hdissSlices : ∀ᵐ t ∂μt,
      Integrable (fun x => deriv (deriv β) (u t x) * ‖G (t, x)‖ ^ 2) μx := by
    filter_upwards [hdiss.prod_right_ae] with t ht
    exact ht
  refine ⟨?_, ?_, hβu, hsource, hdiss⟩
  · filter_upwards [hβuSlices] with t ht
    exact ⟨ht, hβf⟩
  · filter_upwards [hsourceSlices, hdissSlices] with t h₁ h₂
    exact ⟨h₁, h₂⟩

private theorem lionsGlobalChainVolumeLeGibbsOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε a : ℝ) (ha : 0 < a) (K : Set (Phase d))
    (hK : IsCompact K) (hρ : ∀ x ∈ K, a ≤ GKEK.gibbsDensity U ε x) :
    volume.restrict K ≤ (ENNReal.ofReal a)⁻¹ • (GKEK.gibbs U ε).restrict K := by
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  let c : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  have hpoint : (fun _ : Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have haρ : ENNReal.ofReal a ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal (hρ x hx)
    dsimp [c, ρ]
    calc
      1 = ENNReal.ofReal a * (ENNReal.ofReal a)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne'
          ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal a)⁻¹ := by
        gcongr
      _ = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
        rw [mul_comm]
  have hwith := withDensity_mono (μ := volume.restrict K) hpoint
  have hwith' : volume.restrict K ≤
      (volume.restrict K).withDensity (fun x => c * ρ x) := by
    simpa using hwith
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne'
  have hscale := withDensity_smul' (μ := volume.restrict K) c ρ hc
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict K).withDensity ρ = (GKEK.gibbs U ε).restrict K := by
    dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hK.measurableSet]
  rw [hrestrict] at hwith'
  simpa [c] using hwith'

set_option linter.style.haveILetI false in
private theorem lionsGlobalChainIntegrableOnVolumeCompact {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (K : Set (Phase d)) (hK : IsCompact K)
    (a : Phase d → ℝ) (ha : Integrable a (GKEK.gibbs U ε)) :
    IntegrableOn a K volume := by
  obtain ⟨m, _b, hm, _hmb, hρ⟩ :=
    (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).2 K hK
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  letI instLionsGlobalChainGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have haRestrict : Integrable a ((GKEK.gibbs U ε).restrict K) :=
    ha.mono_measure Measure.restrict_le_self
  have haScale : Integrable a (c • (GKEK.gibbs U ε).restrict K) :=
    haRestrict.smul_measure hc
  exact haScale.mono_measure
    (lionsGlobalChainVolumeLeGibbsOnCompact U ε m hm K hK (fun x hx => (hρ x hx).1))

private theorem lionsGlobalChainSpatialCutoffDCT {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (a : X → ℝ) (ha : Integrable a μ)
    (χ : ℕ → X → ℝ) (chiLimit : X → ℝ)
    (hχcont : ∀ j, Continuous (χ j))
    (hχpoint : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 (chiLimit x)))
    (hχbound : ∀ j x, ‖χ j x‖ ≤ 1) :
    Tendsto (fun j => ∫ x, χ j x * a x ∂μ) atTop
      (𝓝 (∫ x, chiLimit x * a x ∂μ)) := by
  have hmeas : ∀ᶠ j in atTop, AEStronglyMeasurable (fun x => χ j x * a x) μ :=
    Eventually.of_forall fun j => (hχcont j).aestronglyMeasurable.mul ha.aestronglyMeasurable
  have hbound : ∀ᶠ j in atTop, ∀ᵐ x ∂μ,
      ‖χ j x * a x‖ ≤ ‖a x‖ := by
    filter_upwards with j
    filter_upwards with x
    calc
      ‖χ j x * a x‖ = ‖χ j x‖ * ‖a x‖ := norm_mul _ _
      _ ≤ 1 * ‖a x‖ := mul_le_mul_of_nonneg_right (hχbound j x) (norm_nonneg _)
      _ = ‖a x‖ := one_mul _
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x * a x) atTop
      (𝓝 (chiLimit x * a x)) := by
    filter_upwards with x
    simpa using (hχpoint x).mul_const (a x)
  exact tendsto_integral_filter_of_dominated_convergence (bound := fun x => ‖a x‖)
    hmeas hbound ha.norm hpoint

private theorem lionsGlobalChainPrefixCutoffDCT {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    (μx : Measure X) [SFinite μx] (T t : ℝ) (ht : t ≤ T)
    (F : ℝ × X → ℝ)
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod μx))
    (χ : ℕ → X → ℝ) (chiLimit : X → ℝ)
    (hχcont : ∀ j, Continuous (χ j)) (hχlimitCont : Continuous chiLimit)
    (hχpoint : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 (chiLimit x)))
    (hχbound : ∀ j x, ‖χ j x‖ ≤ 1) (hχlimitBound : ∀ x, ‖chiLimit x‖ ≤ 1) :
    Tendsto (fun j => ∫ s in Ioo 0 t, ∫ x, χ j x * F (s, x) ∂μx ∂volume) atTop
      (𝓝 (∫ s in Ioo 0 t, ∫ x, chiLimit x * F (s, x) ∂μx ∂volume)) := by
  let μfull : Measure (ℝ × X) := (volume.restrict (Ioo 0 T)).prod μx
  let μprefix : Measure (ℝ × X) := (volume.restrict (Ioo 0 t)).prod μx
  have htime : Ioo 0 t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_le ht⟩
  have hμprefix : μprefix ≤ μfull := by
    dsimp [μprefix, μfull]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htime) le_rfl
  have hFprefix : Integrable F μprefix := hF.mono_measure hμprefix
  let A : ℕ → ℝ × X → ℝ := fun j z => χ j z.2 * F z
  let Alimit : ℝ × X → ℝ := fun z => chiLimit z.2 * F z
  have hFbound : Integrable (fun z => ‖F z‖) μprefix := hFprefix.norm
  have hAmeas (j : ℕ) : AEStronglyMeasurable (A j) μprefix := by
    exact ((hχcont j).comp continuous_snd).aestronglyMeasurable.mul
      hFprefix.aestronglyMeasurable
  have hAlimitMeas : AEStronglyMeasurable Alimit μprefix := by
    exact (hχlimitCont.comp continuous_snd).aestronglyMeasurable.mul
      hFprefix.aestronglyMeasurable
  have hAbound (j : ℕ) : ∀ᵐ z ∂μprefix, ‖A j z‖ ≤ ‖F z‖ := by
    filter_upwards with z
    dsimp [A]
    calc
      ‖χ j z.2 * F z‖ = ‖χ j z.2‖ * ‖F z‖ := norm_mul _ _
      _ ≤ 1 * ‖F z‖ := mul_le_mul_of_nonneg_right (hχbound j z.2) (norm_nonneg _)
      _ = ‖F z‖ := one_mul _
  have hAlimitBound : ∀ᵐ z ∂μprefix, ‖Alimit z‖ ≤ ‖F z‖ := by
    filter_upwards with z
    dsimp [Alimit]
    calc
      ‖chiLimit z.2 * F z‖ = ‖chiLimit z.2‖ * ‖F z‖ := norm_mul _ _
      _ ≤ 1 * ‖F z‖ := mul_le_mul_of_nonneg_right (hχlimitBound z.2) (norm_nonneg _)
      _ = ‖F z‖ := one_mul _
  have hAint (j : ℕ) : Integrable (A j) μprefix := hFbound.mono' (hAmeas j) (hAbound j)
  have hAlimitInt : Integrable Alimit μprefix := hFbound.mono' hAlimitMeas hAlimitBound
  have hApoint : ∀ᵐ z ∂μprefix, Tendsto (fun j => A j z) atTop (𝓝 (Alimit z)) := by
    filter_upwards with z
    dsimp [A, Alimit]
    exact (hχpoint z.2).mul_const (F z)
  have hAmeasEvent : ∀ᶠ j in atTop, AEStronglyMeasurable (A j) μprefix :=
    Eventually.of_forall hAmeas
  have hAboundEvent : ∀ᶠ j in atTop, ∀ᵐ z ∂μprefix, ‖A j z‖ ≤ ‖F z‖ :=
    Eventually.of_forall hAbound
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (bound := fun z => ‖F z‖) hAmeasEvent hAboundEvent hFbound hApoint
  have hprefixEq (j : ℕ) :
      (∫ s in Ioo 0 t, ∫ x, χ j x * F (s, x) ∂μx ∂volume) = ∫ z, A j z ∂μprefix := by
    have hp := MeasureTheory.integral_prod (A j) (hAint j)
    simpa [A, μprefix] using hp.symm
  have hprefixEqLimit :
      (∫ s in Ioo 0 t, ∫ x, chiLimit x * F (s, x) ∂μx ∂volume) = ∫ z, Alimit z ∂μprefix := by
    have hp := MeasureTheory.integral_prod Alimit hAlimitInt
    simpa [Alimit, μprefix] using hp.symm
  have hseqEq : (fun j => ∫ s in Ioo 0 t, ∫ x, χ j x * F (s, x) ∂μx ∂volume) =ᶠ[atTop]
      (fun j => ∫ z, A j z ∂μprefix) := by
    filter_upwards with j
    exact hprefixEq j
  rw [hprefixEqLimit]
  exact hDCT.congr' hseqEq.symm

private theorem lionsGlobalChainSmoothedPotentialNonneg {d : ℕ}
    (U : Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q)
    (ϑ : Pos d → ℝ) (hϑnonneg : ∀ q, 0 ≤ ϑ q) (j : ℕ) (q : Pos d) :
    0 ≤ smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q := by
  rw [smoothedPotential]
  apply integral_nonneg
  intro y
  exact mul_nonneg (mul_nonneg (hU0 (q - y)) (by positivity)) (hϑnonneg _)

private theorem lionsGlobalChainAdjointZeroOutside {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (K : Set (Phase d))
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) (hχK : tsupport χ ⊆ K)
    (x : Phase d) (hx : x ∉ K) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hdata := kineticCauchyPhaseDifferentialData χ hχ
  have hqnot : x ∉ Function.support (fun x => GKEK.gradQ (fun z => χ z.2) (0, x)) := by
    intro hxq
    exact hx (hχK (hdata.1.2 hxq))
  have hpnot : x ∉ Function.support (fun x => GKEK.gradP (fun z => χ z.2) (0, x)) := by
    intro hxp
    exact hx (hχK (hdata.2.1.2 hxp))
  have hDnot : x ∉ Function.support (fun x => GKEK.lapP (fun z => χ z.2) (0, x)) := by
    intro hD
    exact hx (hχK (hdata.2.2.2 hD))
  have hq : GKEK.gradQ (fun z => χ z.2) (0, x) = 0 := by
    by_contra hn
    exact hqnot (Function.mem_support.mpr hn)
  have hp : GKEK.gradP (fun z => χ z.2) (0, x) = 0 := by
    by_contra hn
    exact hpnot (Function.mem_support.mpr hn)
  have hD : GKEK.lapP (fun z => χ z.2) (0, x) = 0 := by
    by_contra hn
    exact hDnot (Function.mem_support.mpr hn)
  simp [GKEK.adjOp, hq, hp, hD]

private theorem lionsGlobalChainAdjointMeasurable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (χ : Phase d → ℝ)
    (hχ : GKEK.IsPhaseTest χ) :
    Measurable (fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) := by
  have hdata := kineticCauchyPhaseDifferentialData χ hχ
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hQ : Continuous (fun x => GKEK.gradQ (fun z => χ z.2) (0, x)) := hdata.1.1
  have hP : Continuous (fun x => GKEK.gradP (fun z => χ z.2) (0, x)) := hdata.2.1.1
  have hD : Continuous (fun x => GKEK.lapP (fun z => χ z.2) (0, x)) := hdata.2.2.1
  have hGradU : Measurable (fun x : Phase d => gradient U x.q) :=
    (TauCeti.measurable_gradient U).comp hqcont.measurable
  change Measurable (fun x =>
    -inner ℝ x.p (GKEK.gradQ (fun z => χ z.2) (0, x)) +
      inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => χ z.2) (0, x)) +
      γ * ε * GKEK.lapP (fun z => χ z.2) (0, x))
  exact (hpcont.measurable.inner hQ.measurable).neg.add
    ((hGradU.sub (hpcont.measurable.const_smul γ)).inner hP.measurable) |>.add
      (hD.measurable.const_mul (γ * ε))

set_option linter.style.haveILetI false in
private theorem lionsGlobalChainTimePairingDCT {X : Type*} [MeasurableSpace X]
    (μx : Measure X) [SFinite μx] (T t : ℝ) (ht : t ≤ T)
    (K : Set X)
    (a : ℝ × X → ℝ)
    (ha : Integrable a ((volume.restrict (Ioo 0 T)).prod μx))
    (b : ℕ → X → ℝ) (bLimit : X → ℝ)
    (hbMeas : ∀ j, Measurable (b j))
    (M : ℝ) (hbBound : ∀ j x, ‖b j x‖ ≤ M)
    (hpair : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Tendsto (fun j => ∫ x in K, a (s, x) * b j x ∂μx) atTop
        (𝓝 (∫ x in K, a (s, x) * bLimit x ∂μx))) :
    Tendsto (fun j => ∫ s in Ioo 0 t, ∫ x in K, a (s, x) * b j x ∂μx ∂volume)
      atTop (𝓝 (∫ s in Ioo 0 t, ∫ x in K, a (s, x) * bLimit x ∂μx)) := by
  let μtime : Measure ℝ := volume.restrict (Ioo 0 t)
  let μK : Measure X := μx.restrict K
  let μfull : Measure (ℝ × X) := (volume.restrict (Ioo 0 T)).prod μx
  let μprefix : Measure (ℝ × X) := μtime.prod μK
  haveI instLionsGlobalChainTimePairingSFiniteRestrict : SFinite μK := by
    dsimp [μK]
    infer_instance
  have htime : Ioo 0 t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_le ht⟩
  have hμprefix : μprefix ≤ μfull := by
    dsimp [μprefix, μtime, μK, μfull]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htime)
      Measure.restrict_le_self
  have hap : Integrable a μprefix := ha.mono_measure hμprefix
  let A : ℕ → ℝ × X → ℝ := fun j z => a z * b j z.2
  have hAmeas (j : ℕ) : AEStronglyMeasurable (A j) μprefix := by
    exact hap.aestronglyMeasurable.mul
      ((hbMeas j).comp measurable_snd).aestronglyMeasurable
  have hAbound (j : ℕ) : ∀ᵐ z ∂μprefix, ‖A j z‖ ≤ ‖a z‖ * M := by
    filter_upwards with z
    dsimp [A]
    calc
      ‖a z * b j z.2‖ = ‖a z‖ * ‖b j z.2‖ := norm_mul _ _
      _ ≤ ‖a z‖ * M := mul_le_mul_of_nonneg_left (hbBound j z.2) (norm_nonneg _)
  have hAint (j : ℕ) : Integrable (A j) μprefix :=
    (hap.norm.const_mul M).mono' (hAmeas j) (by
      filter_upwards [hAbound j] with z hz
      simpa [mul_comm] using hz)
  let g : ℕ → ℝ → ℝ := fun j s => ∫ x, A j (s, x) ∂μK
  have hgInt (j : ℕ) : Integrable (g j) μtime := by
    simpa [g, A, μprefix] using (hAint j).integral_prod_left
  have hgMeas : ∀ᶠ j in atTop, AEStronglyMeasurable (g j) μtime :=
    Eventually.of_forall fun j => (hgInt j).aestronglyMeasurable
  let normA : ℝ × X → ℝ := fun z => ‖a z‖
  have hnormAint : Integrable normA μprefix := hap.norm
  have hnormTime : Integrable (fun s => ∫ x, normA (s, x) ∂μK) μtime := by
    simpa [normA, μprefix] using hnormAint.integral_prod_left
  let bound : ℝ → ℝ := fun s => M * ∫ x, normA (s, x) ∂μK
  have hboundInt : Integrable bound μtime := by
    simpa [bound, mul_comm] using hnormTime.const_mul M
  have hgBound : ∀ᶠ j in atTop, ∀ᵐ s ∂μtime, ‖g j s‖ ≤ bound s := by
    filter_upwards with j
    filter_upwards [(hAint j).prod_right_ae, hnormAint.prod_right_ae] with s hAsec hNsec
    have hmaj : Integrable (fun x => ‖a (s, x)‖) μK := by
      simpa [normA] using hNsec
    have hscaled : Integrable (fun x => M * ‖a (s, x)‖) μK := hmaj.const_mul M
    have hle : ∀ᵐ x ∂μK, ‖a (s, x) * b j x‖ ≤ M * ‖a (s, x)‖ := by
      filter_upwards with x
      calc
        ‖a (s, x) * b j x‖ = ‖a (s, x)‖ * ‖b j x‖ := norm_mul _ _
        _ ≤ ‖a (s, x)‖ * M := mul_le_mul_of_nonneg_left (hbBound j x) (norm_nonneg _)
        _ = M * ‖a (s, x)‖ := mul_comm _ _
    have hint : Integrable (fun x => a (s, x) * b j x) μK := by
      simpa [A] using hAsec
    calc
      ‖g j s‖ ≤ ∫ x, ‖a (s, x) * b j x‖ ∂μK := norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * ‖a (s, x)‖ ∂μK := integral_mono_ae hint.norm hscaled hle
      _ = bound s := by rw [integral_const_mul]
  have hpoint : ∀ᵐ s ∂μtime, Tendsto (fun j => g j s) atTop
      (𝓝 (∫ x in K, a (s, x) * bLimit x ∂μx)) := by
    have hpairTime := hpair.filter_mono (ae_mono (Measure.restrict_mono_set volume htime))
    filter_upwards [hpairTime] with s hps
    simpa [g, A, μK] using hps
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (bound := bound) hgMeas hgBound hboundInt hpoint
  have hlimEq : (∫ s in Ioo 0 t, ∫ x in K, a (s, x) * bLimit x ∂μx ∂volume) =
      ∫ s, (∫ x in K, a (s, x) * bLimit x ∂μx) ∂μtime := by rfl
  have hseqEq : (fun j => ∫ s in Ioo 0 t, ∫ x in K,
      a (s, x) * b j x ∂μx ∂volume) =ᶠ[atTop] (fun j => ∫ s, g j s ∂μtime) := by
    filter_upwards with j
    rfl
  rw [hlimEq]
  exact hDCT.congr' hseqEq.symm

set_option linter.style.haveILetI false in
private theorem lionsGlobalChainOneCutoff {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (G : ℝ × Phase d → Pos d)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ0 : β 0 = 0) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (R : ℝ) (hR : 0 < R) :
    ∃ K : Set (Phase d), IsCompact K ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∫ x, GKEK.hamiltonianCutoff lionsGlobalChainCutoffProfile U R x * β (u t x)
          ∂GKEK.gibbs U ε) +
            γ * ε * ∫ s in Ioo 0 t, ∫ x,
              GKEK.hamiltonianCutoff lionsGlobalChainCutoffProfile U R x *
                (deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2)
                  ∂GKEK.gibbs U ε ∂volume =
          (∫ x, GKEK.hamiltonianCutoff lionsGlobalChainCutoffProfile U R x * β (f x)
            ∂GKEK.gibbs U ε) +
            ((∫ s in Ioo 0 t, ∫ x,
                GKEK.hamiltonianCutoff lionsGlobalChainCutoffProfile U R x *
                  (deriv β (u s x) * r (s, x))
                ∂GKEK.gibbs U ε ∂volume) +
              ∫ s in Ioo 0 t, ∫ x in K, β (u s x) *
                GKEK.hamiltonianCutoffLimitOperatorValue
                  lionsGlobalChainCutoffProfile U γ ε R x
                  ∂GKEK.gibbs U ε ∂volume) := by
  classical
  let ϑ : Pos d → ℝ := lionsGlobalChainPotentialMollifier
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χR : Phase d → ℝ := fun x =>
    GKEK.hamiltonianCutoff lionsGlobalChainCutoffProfile U R x
  let χRj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff lionsGlobalChainCutoffProfile (Uj j) R x
  let Χ : Set (Phase d → ℝ) := Set.range χRj
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf
    lionsGlobalChainCutoffProfile lionsGlobalChainCutoffProfileData.1
    lionsGlobalChainCutoffProfileData.2.1 lionsGlobalChainCutoffProfileData.2.2.1
    lionsGlobalChainCutoffProfileData.2.2.2.1 lionsGlobalChainCutoffProfileData.2.2.2.2
    ϑ lionsGlobalChainPotentialMollifierData.1
    lionsGlobalChainPotentialMollifierData.2.1 lionsGlobalChainPotentialMollifierData.2.2.1
    lionsGlobalChainPotentialMollifierData.2.2.2.1
    lionsGlobalChainPotentialMollifierData.2.2.2.2 R hR
  dsimp only [χR, χRj, Uj, ϑ] at happ
  rcases happ with ⟨_, _, _, hKj, _hvalue, huniform, _hmomentum,
    _htransportZero, _htransportFormula, _htransportL2, _htransportPair,
    _hmono, _hcutoffLimit⟩
  have hΧcount : Χ.Countable := Set.countable_range χRj
  have hΧtest : ∀ χ ∈ Χ, GKEK.IsPhaseTest χ := by
    intro χ hχ
    rcases hχ with ⟨j, rfl⟩
    exact (hKj j).2
  have hlocal := lionsLocalChain hd U γ ε T hγ hε hT hLip hU0 hConf
    u r f hf hr G hgraph hG hGmem hweak β hβ hβ0 hβ'0 hβ'' Χ hΧcount hΧtest
  have hlocalAll : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j : ℕ,
      (∫ x, χRj j x * β (u t x) ∂GKEK.gibbs U ε) +
        γ * ε * ∫ s in Ioo 0 t, ∫ x,
          χRj j x * (deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2)
            ∂GKEK.gibbs U ε ∂volume =
      (∫ x, χRj j x * β (f x) ∂GKEK.gibbs U ε) +
        ∫ s in Ioo 0 t, ∫ x,
          χRj j x * (deriv β (u s x) * r (s, x))
            ∂GKEK.gibbs U ε ∂volume +
        ∫ s in Ioo 0 t, ∫ x,
          β (u s x) * GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x)
            ∂GKEK.gibbs U ε ∂volume := by
    filter_upwards [hlocal] with t ht
    intro j
    simpa [mul_assoc, add_assoc] using ht (χRj j) ⟨j, rfl⟩
  have hInt := lionsGlobalChainIntegrability U ε T u r f hf hr G hgraph hGmem
    β hβ hβ0 hβ'0 hβ''
  rcases hInt with ⟨hEndpointInt, _hProductSlices, hBetaProductInt,
    hSourceInt, hDissInt⟩
  let μx : Measure (Phase d) := GKEK.gibbs U ε
  letI instLionsGlobalChainGibbsSFinite : SFinite μx := by
    dsimp [μx, GKEK.gibbs]
    infer_instance
  let F : Phase d → ℝ := fun x =>
    GKEK.hamiltonianCutoffLimitOperatorValue
      lionsGlobalChainCutoffProfile U γ ε R x
  let b : ℕ → Phase d → ℝ := fun j x =>
    GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x)
  have hprof := lionsGlobalChainCutoffProfileData
  have hopBound := kineticCauchyCutoffOperatorBound hd U γ ε R hγ hε hR hLip hU0 hConf
    lionsGlobalChainCutoffProfile hprof.1 hprof.2.1 hprof.2.2.1
    hprof.2.2.2.1 hprof.2.2.2.2 ϑ lionsGlobalChainPotentialMollifierData.1
    lionsGlobalChainPotentialMollifierData.2.1 lionsGlobalChainPotentialMollifierData.2.2.1
    lionsGlobalChainPotentialMollifierData.2.2.2.1 lionsGlobalChainPotentialMollifierData.2.2.2.2
  rcases hopBound with ⟨K, hK, hKU, hKjOp, C, hC, hOpBound⟩
  have hAdjAll := kineticCutoffBoundsAdmissibleTest hd U γ ε hγ hε hLip hU0 hConf
    lionsGlobalChainCutoffProfile hprof.1 hprof.2.1 hprof.2.2.1
    hprof.2.2.2.1 hprof.2.2.2.2 ϑ lionsGlobalChainPotentialMollifierData.1
    lionsGlobalChainPotentialMollifierData.2.1 lionsGlobalChainPotentialMollifierData.2.2.1
    lionsGlobalChainPotentialMollifierData.2.2.2.1 lionsGlobalChainPotentialMollifierData.2.2.2.2
    R hR K hK hKjOp hKU
  rcases hAdjAll with ⟨_, hAdjRest⟩
  let σzero : GKEK.SignedRadonMeasureOn K :=
    ⟨0, 0, Measure.Regular.zero, Measure.Regular.zero,
      Measure.MutuallySingular.zero_left⟩
  have hAdjRest0 := hAdjRest σzero
  have hAdjRest1 := hAdjRest0.2 σzero ⟨0, by omega⟩
  have hzeroLocal : LocallyIntegrableOn (fun _ : Phase d => (0 : ℝ)) K volume :=
    locallyIntegrableOn_const 0
  have hAdjLimit (a : Phase d → ℝ) (ha : LocallyIntegrableOn a K volume) :
      Tendsto (fun j => ∫ x in K, a x * b j x ∂μx) atTop
        (𝓝 (∫ x in K, a x * F x ∂μx)) := by
    simpa [b, F, μx] using (hAdjRest1.2.2 a ha).2.2
  have hIntOn : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      LocallyIntegrableOn (fun x => β (u s x)) K volume := by
    filter_upwards [hEndpointInt] with s hs
    exact (lionsGlobalChainIntegrableOnVolumeCompact hd U ε hε hLip hU0 hConf
      K hK (fun x => β (u s x)) hs.1).locallyIntegrableOn
  have hPairAE : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Tendsto (fun j => ∫ x in K, β (u s x) * b j x ∂μx) atTop
        (𝓝 (∫ x in K, β (u s x) * F x ∂μx)) := by
    filter_upwards [hIntOn] with s hs
    exact hAdjLimit (fun x => β (u s x)) hs
  have hAdjMeas (j : ℕ) : Measurable (b j) := by
    simpa [b] using lionsGlobalChainAdjointMeasurable U γ ε (χRj j) (hKj j).2
  have hAdjZero (j : ℕ) (x : Phase d) (hx : x ∉ K) : b j x = 0 := by
    apply lionsGlobalChainAdjointZeroOutside U γ ε K (χRj j) (hKj j).2
      (hKjOp j) x hx
  have hAdjBound (j : ℕ) (x : Phase d) : ‖b j x‖ ≤ C := by
    by_cases hx : x ∈ K
    · have hsum := hOpBound j x hx
      have habs : |b j x| ≤ C := by
        dsimp [b]
        linarith [abs_nonneg (GKEK.generator U γ ε
          (fun z => χRj j z.2) (0, x))]
      simpa only [Real.norm_eq_abs] using habs
    · rw [hAdjZero j x hx]
      simp [hC]
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hhamcont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hLip.continuous.comp hqcont).add ((continuous_norm.comp hpcont).pow 2 |>.div_const 2)
  have hχRcont : Continuous χR := by
    change Continuous (fun x => lionsGlobalChainCutoffProfile (GKEK.ham U x / R))
    exact hprof.1.continuous.comp (hhamcont.div_const R)
  have hχRjcont (j : ℕ) : Continuous (χRj j) := (hKj j).2.1.continuous
  have hχRpoint (x : Phase d) : Tendsto (fun j => χRj j x) atTop (𝓝 (χR x)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [huniform η hη] with j hj
    simpa [Real.dist_eq, χR, χRj] using hj x
  have hχRjbound (j : ℕ) (x : Phase d) : ‖χRj j x‖ ≤ 1 := by
    have hUj0 : ∀ q, 0 ≤ Uj j q := by
      intro q
      exact lionsGlobalChainSmoothedPotentialNonneg U hU0 ϑ
        lionsGlobalChainPotentialMollifierData.2.2.1 j q
    have hH : 0 ≤ GKEK.ham (Uj j) x := by
      rw [GKEK.ham]
      exact add_nonneg (hUj0 x.q) (by positivity)
    have harg : 0 ≤ GKEK.ham (Uj j) x / R := div_nonneg hH hR.le
    change ‖lionsGlobalChainCutoffProfile (GKEK.ham (Uj j) x / R)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hprof.2.2.1 _ harg).1]
    exact (hprof.2.2.1 _ harg).2
  have hχRbound (x : Phase d) : ‖χR x‖ ≤ 1 := by
    have hH : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have harg : 0 ≤ GKEK.ham U x / R := div_nonneg hH hR.le
    change ‖lionsGlobalChainCutoffProfile (GKEK.ham U x / R)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hprof.2.2.1 _ harg).1]
    exact (hprof.2.2.1 _ harg).2
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlocalAll, hEndpointInt, hIntOn,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo 0 T))]
    with t hlocalt hEndpointt hIntOnt ht
  have htT : t ≤ T := le_of_lt ht.2
  have hAdjTimeConv := lionsGlobalChainTimePairingDCT μx T t htT K
    (fun z => β (u z.1 z.2)) hBetaProductInt b F hAdjMeas C hAdjBound hPairAE
  have hAdjInnerEq (j : ℕ) (s : ℝ) :
      (∫ x, β (u s x) * b j x ∂μx) =
        (∫ x in K, β (u s x) * b j x ∂μx) := by
    have hfun : (fun x => β (u s x) * b j x) =
        K.indicator (fun x => β (u s x) * b j x) := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hAdjZero j x hx]
    calc
      ∫ x, β (u s x) * b j x ∂μx =
          ∫ x, K.indicator (fun x => β (u s x) * b j x) x ∂μx := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => congrFun hfun x
      _ = ∫ x in K, β (u s x) * b j x ∂μx :=
        integral_indicator hK.measurableSet
  have hAdjTimeEq (j : ℕ) :
      (∫ s in Ioo 0 t, ∫ x, β (u s x) * b j x ∂μx ∂volume) =
        (∫ s in Ioo 0 t, ∫ x in K, β (u s x) * b j x ∂μx ∂volume) := by
    apply integral_congr_ae
    filter_upwards with s
    exact hAdjInnerEq j s
  have hAdjTimeConvFull : Tendsto
      (fun j => ∫ s in Ioo 0 t, ∫ x, β (u s x) * b j x ∂μx ∂volume) atTop
      (𝓝 (∫ s in Ioo 0 t, ∫ x in K, β (u s x) * F x ∂μx ∂volume)) := by
    exact hAdjTimeConv.congr' (Filter.Eventually.of_forall fun j => (hAdjTimeEq j).symm)
  have hEndConv := lionsGlobalChainSpatialCutoffDCT μx
    (fun x => β (u t x)) hEndpointt.1 χRj χR hχRjcont hχRpoint hχRjbound
  have hInitConv := lionsGlobalChainSpatialCutoffDCT μx
    (fun x => β (f x)) hEndpointt.2 χRj χR hχRjcont hχRpoint hχRjbound
  have hDissConv := lionsGlobalChainPrefixCutoffDCT μx T t htT
    (fun z => deriv (deriv β) (u z.1 z.2) * ‖G z‖ ^ 2) hDissInt
    χRj χR hχRjcont hχRcont hχRpoint hχRjbound hχRbound
  have hSourceConv := lionsGlobalChainPrefixCutoffDCT μx T t htT
    (fun z => deriv β (u z.1 z.2) * r z) hSourceInt
    χRj χR hχRjcont hχRcont hχRpoint hχRjbound hχRbound
  let lhs : ℕ → ℝ := fun j =>
    (∫ x, χRj j x * β (u t x) ∂μx) + γ * ε *
      ∫ s in Ioo 0 t, ∫ x,
        χRj j x * (deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2)
          ∂μx ∂volume
  let rhs : ℕ → ℝ := fun j =>
    (∫ x, χRj j x * β (f x) ∂μx) +
      ((∫ s in Ioo 0 t, ∫ x,
          χRj j x * (deriv β (u s x) * r (s, x)) ∂μx ∂volume) +
        ∫ s in Ioo 0 t, ∫ x, β (u s x) * b j x ∂μx ∂volume)
  have hLhsConv : Tendsto lhs atTop
      (𝓝 ((∫ x, χR x * β (u t x) ∂μx) + γ * ε *
        ∫ s in Ioo 0 t, ∫ x,
          χR x * (deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2)
            ∂μx ∂volume)) := by
    simpa [lhs] using hEndConv.add (tendsto_const_nhds.mul hDissConv)
  have hRhsConv : Tendsto rhs atTop
      (𝓝 ((∫ x, χR x * β (f x) ∂μx) +
        ((∫ s in Ioo 0 t, ∫ x,
            χR x * (deriv β (u s x) * r (s, x)) ∂μx ∂volume) +
          ∫ s in Ioo 0 t, ∫ x in K, β (u s x) * F x ∂μx ∂volume))) := by
    exact hInitConv.add (hSourceConv.add hAdjTimeConvFull)
  have hseqEq : lhs =ᶠ[atTop] rhs := by
    filter_upwards with j
    dsimp [lhs, rhs]
    simpa [mul_assoc, add_assoc] using hlocalt j
  have hlim := tendsto_nhds_unique (hLhsConv.congr' hseqEq) hRhsConv
  simpa [lhs, rhs, χR, μx] using hlim

private theorem lionsGlobalChainCutoffValueContinuous {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (γ ε R : ℝ) (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) :
    Continuous (GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R) := by
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hhamcont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hLip.continuous.comp hqcont).add
      ((continuous_norm.comp hpcont).pow 2 |>.div_const 2)
  have hχsmooth' : ContDiff ℝ ∞ (deriv χ₀) :=
    (contDiff_infty_iff_deriv.mp hχsmooth).2
  have hχ' : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hχ'' : Continuous (deriv (deriv χ₀)) :=
    hχsmooth'.continuous_deriv (n := ∞) (by norm_num)
  have hpNorm : Continuous (fun x : Phase d => ‖x.p‖ ^ 2) :=
    (continuous_norm.comp hpcont).pow 2
  have hs : Continuous (fun x : Phase d => GKEK.ham U x / R) :=
    hhamcont.div_const R
  have hχ's : Continuous (fun x : Phase d => deriv χ₀ (GKEK.ham U x / R)) :=
    hχ'.comp hs
  have hχ''s : Continuous
      (fun x : Phase d => deriv (deriv χ₀) (GKEK.ham U x / R)) := hχ''.comp hs
  unfold GKEK.hamiltonianCutoffLimitOperatorValue
  dsimp only
  fun_prop

private theorem lionsGlobalChainResidualAbsDCT {d : ℕ}
    (μ : Measure (ℝ × Phase d)) (g : ℝ × Phase d → ℝ)
    (hg : Integrable g μ) (F : ℕ → Phase d → ℝ)
    (hFcont : ∀ n, Continuous (F n)) (C : ℝ)
    (hFbound : ∀ n x, ‖F n x‖ ≤ C)
    (hFzero : ∀ x, ∀ᶠ n in atTop, F n x = 0) :
    Tendsto (fun n => ∫ z, ‖g z * F n z.2‖ ∂μ) atTop (𝓝 0) := by
  let A : ℕ → ℝ × Phase d → ℝ := fun n z => ‖g z * F n z.2‖
  have hAmeas (n : ℕ) : AEStronglyMeasurable (A n) μ := by
    exact (hg.aestronglyMeasurable.mul
      ((hFcont n).measurable.comp measurable_snd).aestronglyMeasurable).norm
  have hAbound (n : ℕ) : ∀ᵐ z ∂μ, ‖A n z‖ ≤ C * ‖g z‖ := by
    filter_upwards with z
    have hprod : ‖g z * F n z.2‖ ≤ C * ‖g z‖ := by
      calc
        ‖g z * F n z.2‖ = ‖g z‖ * ‖F n z.2‖ := norm_mul _ _
        _ ≤ ‖g z‖ * C := mul_le_mul_of_nonneg_left (hFbound n z.2) (norm_nonneg _)
        _ = C * ‖g z‖ := by ring
    simpa [A] using hprod
  have hAint (n : ℕ) : Integrable (A n) μ := by
    apply (hg.norm.const_mul C).mono' (hAmeas n)
    filter_upwards [hAbound n] with z hz
    simpa [A] using hz
  have hApoint : ∀ᵐ z ∂μ, Tendsto (fun n => A n z) atTop (𝓝 0) := by
    filter_upwards with z
    have hAeq : (fun n => A n z) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [hFzero z.2] with n hn
      simp [A, hn]
    exact tendsto_const_nhds.congr' hAeq.symm
  simpa [A] using tendsto_integral_filter_of_dominated_convergence
    (bound := fun z => C * ‖g z‖)
    (Eventually.of_forall hAmeas) (Eventually.of_forall hAbound)
    (hg.norm.const_mul C) hApoint

set_option linter.style.haveILetI false in
private theorem lionsGlobalChainCompactPairingBound {d : ℕ}
    (μx : Measure (Phase d)) [SFinite μx] (T t : ℝ) (ht : t ≤ T)
    (K : Set (Phase d)) (A : ℝ × Phase d → ℝ)
    (hA : Integrable A ((volume.restrict (Ioo 0 T)).prod μx)) :
    ‖∫ s in Ioo 0 t, ∫ x in K, A (s, x) ∂μx ∂volume‖ ≤
      ∫ z, ‖A z‖ ∂((volume.restrict (Ioo 0 T)).prod μx) := by
  let μK : Measure (Phase d) := μx.restrict K
  let μprefix : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 t)).prod μK
  let μstrip : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod μx
  letI instLionsGlobalChainCompactPairingSFinite : SFinite μK := by
    dsimp [μK]
    infer_instance
  have htime : Ioo 0 t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_le ht⟩
  have hμprefix : μprefix ≤ μstrip := by
    dsimp [μprefix, μstrip, μK]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htime)
      Measure.restrict_le_self
  have hApre : Integrable A μprefix := hA.mono_measure hμprefix
  have hprod := MeasureTheory.integral_prod A hApre
  have hEq : (∫ s in Ioo 0 t, ∫ x in K, A (s, x) ∂μx ∂volume) =
      ∫ z, A z ∂μprefix := by
    simpa [μprefix, μK] using hprod.symm
  calc
    ‖∫ s in Ioo 0 t, ∫ x in K, A (s, x) ∂μx ∂volume‖ =
        ‖∫ z, A z ∂μprefix‖ := congrArg (fun x : ℝ => ‖x‖) hEq
    _ ≤ ∫ z, ‖A z‖ ∂μprefix := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖A z‖ ∂μstrip :=
      integral_mono_measure hμprefix (Filter.Eventually.of_forall fun z => norm_nonneg _)
        hA.norm

set_option linter.style.haveILetI false in
/-- The whole-space chain identity with initial value: the whole-space Lions chain identity and
endpoint integrability. -/
theorem lionsGlobalChain {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (G : ℝ × Phase d → Pos d)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ0 : β 0 = 0)
    (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x => β (u t x)) (GKEK.gibbs U ε) ∧
        Integrable (fun x => β (f x)) (GKEK.gibbs U ε)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x => deriv β (u t x) * r (t, x)) (GKEK.gibbs U ε) ∧
        Integrable (fun x => deriv (deriv β) (u t x) * ‖G (t, x)‖ ^ 2)
          (GKEK.gibbs U ε)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x, β (u t x) ∂GKEK.gibbs U ε) + γ * ε *
          ∫ s in Ioo 0 t, ∫ x,
            deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume =
        (∫ x, β (f x) ∂GKEK.gibbs U ε) +
          ∫ s in Ioo 0 t, ∫ x,
            deriv β (u s x) * r (s, x) ∂GKEK.gibbs U ε ∂volume) := by
  classical
  let μx : Measure (Phase d) := GKEK.gibbs U ε
  let μstrip : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod μx
  letI instLionsGlobalChainGibbsSFinite : SFinite μx := by
    dsimp [μx, GKEK.gibbs]
    infer_instance
  let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  let χ : ℕ → Phase d → ℝ := fun n x =>
    GKEK.hamiltonianCutoff lionsGlobalChainCutoffProfile U (Rseq n) x
  let F : ℕ → Phase d → ℝ := fun n x =>
    GKEK.hamiltonianCutoffLimitOperatorValue
      lionsGlobalChainCutoffProfile U γ ε (Rseq n) x
  let g : ℝ × Phase d → ℝ := fun z => β (u z.1 z.2)
  let A : ℕ → ℝ × Phase d → ℝ := fun n z => g z * F n z.2
  have hRseq : Tendsto Rseq atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hRone (n : ℕ) : 1 ≤ Rseq n := by
    change (1 : ℝ) ≤ (n : ℝ) + 1
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hRpos (n : ℕ) : 0 < Rseq n := lt_of_lt_of_le zero_lt_one (hRone n)
  have hInt := lionsGlobalChainIntegrability U ε T u r f hf hr G hgraph hGmem
    β hβ hβ0 hβ'0 hβ''
  rcases hInt with ⟨hEndpointInt, hSliceInt, hBetaProductInt, hSourceInt, hDissInt⟩
  have hprof := lionsGlobalChainCutoffProfileData
  have hprofileLimits := kineticCutoffApproximationProfileLimits U hU0
    lionsGlobalChainCutoffProfile hprof.2.1 hprof.2.2.2.1
  have hχpoint (x : Phase d) : Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    simpa [Function.comp_def, χ, Rseq] using (hprofileLimits.2 x).comp hRseq
  have hhamnonneg (x : Phase d) : 0 ≤ GKEK.ham U x := by
    rw [GKEK.ham]
    exact add_nonneg (hU0 x.q) (by positivity)
  have hχcont (n : ℕ) : Continuous (χ n) := by
    have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
      exact continuous_fst.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hhamcont : Continuous (GKEK.ham U) := by
      change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hLip.continuous.comp hqcont).add
        ((continuous_norm.comp hpcont).pow 2 |>.div_const 2)
    change Continuous (fun x : Phase d =>
      lionsGlobalChainCutoffProfile (GKEK.ham U x / Rseq n))
    exact hprof.1.continuous.comp (hhamcont.div_const (Rseq n))
  have hχbound (n : ℕ) (x : Phase d) : ‖χ n x‖ ≤ 1 := by
    have harg : 0 ≤ GKEK.ham U x / Rseq n := div_nonneg (hhamnonneg x) (hRpos n).le
    change ‖lionsGlobalChainCutoffProfile (GKEK.ham U x / Rseq n)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hprof.2.2.1 _ harg).1]
    exact (hprof.2.2.1 _ harg).2
  have hFcont (n : ℕ) : Continuous (F n) :=
    lionsGlobalChainCutoffValueContinuous U hLip γ ε (Rseq n)
      lionsGlobalChainCutoffProfile hprof.1
  obtain ⟨Ctail, hCtail, hTail⟩ := kineticCutoffBounds hd γ ε hγ hε
    lionsGlobalChainCutoffProfile hprof.1 hprof.2.1 hprof.2.2.1
    hprof.2.2.2.1 hprof.2.2.2.2
  have hTailAt (n : ℕ) := hTail U hLip hU0 hConf (Rseq n) (hRone n)
  have hFbound (n : ℕ) (x : Phase d) : ‖F n x‖ ≤ Ctail := by
    have hv := (hTailAt n).2.1 x
    rw [Real.norm_eq_abs]
    have hind : Set.indicator
        {x | Rseq n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * Rseq n}
        (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : Rseq n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * Rseq n
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    calc
      |F n x| ≤ Ctail * Set.indicator
          {x | Rseq n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * Rseq n}
          (fun _ => (1 : ℝ)) x := by simpa [F, Rseq] using hv
      _ ≤ Ctail := by nlinarith [hCtail]
  have hFzero (x : Phase d) : ∀ᶠ n in atTop, F n x = 0 := by
    filter_upwards [hRseq.eventually (eventually_gt_atTop (GKEK.ham U x))]
      with n hn
    have hv := (hTailAt n).2.1 x
    have hind : Set.indicator
        {x | Rseq n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * Rseq n}
        (fun _ => (1 : ℝ)) x = 0 := by
      simp [Set.indicator, not_le_of_gt hn]
    have habs : |F n x| ≤ 0 := by
      simpa [F, Rseq, hind] using hv
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  have hAmeas (n : ℕ) : AEStronglyMeasurable (A n) μstrip := by
    exact hBetaProductInt.aestronglyMeasurable.mul
      ((hFcont n).measurable.comp measurable_snd).aestronglyMeasurable
  have hAbound (n : ℕ) : ∀ᵐ z ∂μstrip, ‖A n z‖ ≤ Ctail * ‖g z‖ := by
    filter_upwards with z
    have hprod : ‖g z * F n z.2‖ ≤ Ctail * ‖g z‖ := by
      calc
        ‖g z * F n z.2‖ = ‖g z‖ * ‖F n z.2‖ := norm_mul _ _
        _ ≤ ‖g z‖ * Ctail := mul_le_mul_of_nonneg_left
          (hFbound n z.2) (norm_nonneg _)
        _ = Ctail * ‖g z‖ := by ring
    simpa [A] using hprod
  have hAint (n : ℕ) : Integrable (A n) μstrip := by
    apply (hBetaProductInt.norm.const_mul Ctail).mono' (hAmeas n)
    filter_upwards [hAbound n] with z hz
    simpa [A, g, Function.uncurry, norm_mul, Real.norm_eq_abs] using hz
  have hResidualAbs := lionsGlobalChainResidualAbsDCT μstrip g hBetaProductInt
    F hFcont Ctail hFbound hFzero
  have hOneCutoff (n : ℕ) := lionsGlobalChainOneCutoff hd U γ ε T hγ hε hT
    hLip hU0 hConf u r f hf hr G hgraph hG hGmem hweak β hβ hβ0 hβ'0 hβ''
    (Rseq n) (hRpos n)
  let K : ℕ → Set (Phase d) := fun n => Classical.choose (hOneCutoff n)
  have hK (n : ℕ) : IsCompact (K n) ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x, χ n x * β (u t x) ∂μx) +
          γ * ε * ∫ s in Ioo 0 t, ∫ x,
            χ n x * (deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2)
              ∂μx ∂volume =
        (∫ x, χ n x * β (f x) ∂μx) +
          ((∫ s in Ioo 0 t, ∫ x,
              χ n x * (deriv β (u s x) * r (s, x)) ∂μx ∂volume) +
            ∫ s in Ioo 0 t, ∫ x in K n,
              β (u s x) * F n x ∂μx ∂volume) := by
    simpa [K, χ, F, Rseq] using Classical.choose_spec (hOneCutoff n)
  have hCutAE : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ n : ℕ,
      (∫ x, χ n x * β (u t x) ∂μx) +
          γ * ε * ∫ s in Ioo 0 t, ∫ x,
            χ n x * (deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2)
              ∂μx ∂volume =
        (∫ x, χ n x * β (f x) ∂μx) +
          ((∫ s in Ioo 0 t, ∫ x,
              χ n x * (deriv β (u s x) * r (s, x)) ∂μx ∂volume) +
            ∫ s in Ioo 0 t, ∫ x in K n,
              β (u s x) * F n x ∂μx ∂volume) := by
    rw [ae_all_iff]
    intro n
    exact (hK n).2
  have hχLimitContinuous : Continuous fun _ : Phase d => (1 : ℝ) := continuous_const
  have hχLimitBound (x : Phase d) : ‖(1 : ℝ)‖ ≤ 1 := by simp
  refine ⟨hEndpointInt, hSliceInt, ?_⟩
  filter_upwards [hCutAE, hEndpointInt,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo 0 T))]
    with t hcutAt hEndpointAt ht
  have htT : t ≤ T := le_of_lt ht.2
  have hEndConv : Tendsto (fun n => ∫ x, χ n x * β (u t x) ∂μx) atTop
      (𝓝 (∫ x, β (u t x) ∂μx)) := by
    simpa using lionsGlobalChainSpatialCutoffDCT μx
      (fun x => β (u t x)) hEndpointAt.1 χ (fun _ => 1)
      hχcont hχpoint hχbound
  have hInitConv : Tendsto (fun n => ∫ x, χ n x * β (f x) ∂μx) atTop
      (𝓝 (∫ x, β (f x) ∂μx)) := by
    simpa using lionsGlobalChainSpatialCutoffDCT μx
      (fun x => β (f x)) hEndpointAt.2 χ (fun _ => 1)
      hχcont hχpoint hχbound
  have hDissConv : Tendsto
      (fun n => ∫ s in Ioo 0 t, ∫ x,
        χ n x * (deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2) ∂μx ∂volume)
      atTop (𝓝 (∫ s in Ioo 0 t, ∫ x,
        deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2 ∂μx ∂volume)) := by
    simpa using lionsGlobalChainPrefixCutoffDCT μx T t htT
      (fun z => deriv (deriv β) (u z.1 z.2) * ‖G z‖ ^ 2) hDissInt
      χ (fun _ => 1) hχcont hχLimitContinuous hχpoint hχbound hχLimitBound
  have hSourceConv : Tendsto
      (fun n => ∫ s in Ioo 0 t, ∫ x,
        χ n x * (deriv β (u s x) * r (s, x)) ∂μx ∂volume)
      atTop (𝓝 (∫ s in Ioo 0 t, ∫ x,
        deriv β (u s x) * r (s, x) ∂μx ∂volume)) := by
    simpa using lionsGlobalChainPrefixCutoffDCT μx T t htT
      (fun z => deriv β (u z.1 z.2) * r z) hSourceInt
      χ (fun _ => 1) hχcont hχLimitContinuous hχpoint hχbound hχLimitBound
  let residual : ℕ → ℝ := fun n =>
    ∫ s in Ioo 0 t, ∫ x in K n, A n (s, x) ∂μx ∂volume
  have hResidualBound (n : ℕ) : ‖residual n‖ ≤
      ∫ z, ‖A n z‖ ∂μstrip := by
    simpa [residual, μstrip] using
      lionsGlobalChainCompactPairingBound μx T t htT (K n) (A n) (hAint n)
  have hResidual : Tendsto residual atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hResidualAbs.eventually (Metric.ball_mem_nhds 0 hη)] with n hn
    have hnonneg : 0 ≤ ∫ z, ‖g z * F n z.2‖ ∂μstrip :=
      integral_nonneg (fun _ => norm_nonneg _)
    have habssmall : |∫ z, ‖g z * F n z.2‖ ∂μstrip| < η := by
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    have hsmall : (∫ z, ‖A n z‖ ∂μstrip) < η := by
      rw [abs_of_nonneg hnonneg] at habssmall
      simpa [A, g, Function.uncurry, norm_mul, Real.norm_eq_abs] using habssmall
    have hnorm := (hResidualBound n).trans_lt hsmall
    simpa [Metric.mem_ball, Real.dist_eq] using hnorm
  let lhs : ℕ → ℝ := fun n =>
    (∫ x, χ n x * β (u t x) ∂μx) +
      γ * ε * ∫ s in Ioo 0 t, ∫ x,
        χ n x * (deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2) ∂μx ∂volume
  let rhs : ℕ → ℝ := fun n =>
    (∫ x, χ n x * β (f x) ∂μx) +
      ((∫ s in Ioo 0 t, ∫ x,
          χ n x * (deriv β (u s x) * r (s, x)) ∂μx ∂volume) + residual n)
  have hLhsConv : Tendsto lhs atTop (𝓝 ((∫ x, β (u t x) ∂μx) +
      γ * ε * ∫ s in Ioo 0 t, ∫ x,
        deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2 ∂μx ∂volume)) := by
    simpa [lhs] using hEndConv.add (tendsto_const_nhds.mul hDissConv)
  have hRhsConv : Tendsto rhs atTop (𝓝 ((∫ x, β (f x) ∂μx) +
      ∫ s in Ioo 0 t, ∫ x, deriv β (u s x) * r (s, x) ∂μx ∂volume)) := by
    simpa [rhs, add_zero, add_assoc] using hInitConv.add (hSourceConv.add hResidual)
  have hseqEq : lhs =ᶠ[atTop] rhs := by
    filter_upwards [Filter.Eventually.of_forall hcutAt] with n hcutn
    dsimp [lhs, rhs, residual]
    simpa [χ, F, A, g, μx, Rseq, mul_assoc, add_assoc] using hcutn
  have hlim := tendsto_nhds_unique (hLhsConv.congr' hseqEq) hRhsConv
  simpa [lhs, rhs, residual, μx, add_assoc] using hlim


end GKEK.Internal.Cauchy

end
