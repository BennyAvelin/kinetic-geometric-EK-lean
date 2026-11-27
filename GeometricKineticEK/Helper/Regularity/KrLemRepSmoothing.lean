/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrLemGroup
public import GeometricKineticEK.Helper.Regularity.KrLemFund
import GeometricKineticEK.Helper.Regularity.KrLemRepSmoothing.GroupMollifyChangeVariables
import GeometricKineticEK.Helper.Regularity.KrLemRepSmoothing.KernelIntegralDivergence
import GeometricKineticEK.Helper.Regularity.KrLemRepSmoothing.ScalarTestPairings

/-! # Compactly supported smoothing of the equation

The smoothing step in the proof of the whole-space retarded representation. -/

@[expose] public section

open MeasureTheory
open Filter Topology
open InnerProductSpace
open scoped ContDiff ENNReal Laplacian

namespace GKEK.Internal.Regularity

private instance instKrLemRepSmoothingVolumeAddLeftInvariant {d : ℕ} :
    (volume : Measure (ℝ × GKEK.Phase d)).IsAddLeftInvariant where
  map_add_left_eq_self a := by
    have hprod : MeasurePreserving
        (Prod.map (fun t : ℝ => a.1 + t)
          (fun x : GKEK.Phase d => a.2 + x))
        ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)))
        ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))) :=
      MeasurePreserving.prod
        (measurePreserving_add_left (volume : Measure ℝ) a.1)
        (measurePreserving_add_left (volume : Measure (GKEK.Phase d)) a.2)
    have hfun : (fun z : ℝ × GKEK.Phase d => a + z) =
        Prod.map (fun t : ℝ => a.1 + t)
          (fun x : GKEK.Phase d => a.2 + x) := by
      funext z
      rfl
    rw [Measure.volume_eq_prod, hfun, hprod.map_eq]

private instance instKrLemRepSmoothingVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := {}

private theorem krLemRepSmoothing_integral_comp_unit_jacobian
    {d : ℕ} (g : ℝ × GKEK.Phase d → ℝ)
    (T : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (hbij : Function.Bijective T) (hT : ContDiff ℝ ∞ T)
    (hdet : ∀ z, |LinearMap.det (fderiv ℝ T z).toLinearMap| = 1) :
    ∫ z, g (T z) ∂volume = ∫ z, g z ∂volume := by
  have hdiff : ∀ z, HasFDerivWithinAt T (fderiv ℝ T z) Set.univ z := by
    intro z
    exact ((hT.differentiable (by norm_num) z).hasFDerivAt).hasFDerivWithinAt
  have himage := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (s := Set.univ) (f := T) (f' := fun z => fderiv ℝ T z)
    MeasurableSet.univ (fun z _ => hdiff z) (Set.injOn_univ.mpr hbij.1) g
  simpa [Set.image_univ_of_surjective hbij.2, hdet] using himage.symm

private theorem krLemRepSmoothing_integral_inv_mul
    {d : ℕ} (z : ℝ × GKEK.Phase d) (g : ℝ × GKEK.Phase d → ℝ) :
    ∫ w, g (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) z) ∂volume =
      ∫ w, g w ∂volume := by
  rcases groupJacobians z with ⟨_, hright, hinv, _, hrightCD, hinvCD, hdet⟩
  have hfirst := krLemRepSmoothing_integral_comp_unit_jacobian
    (fun u => g (GKEK.kolmogorovMul u z)) GKEK.kolmogorovInv hinv hinvCD
    (fun w => (hdet w).2.2)
  have hsecond := krLemRepSmoothing_integral_comp_unit_jacobian
    g (fun u => GKEK.kolmogorovMul u z) hright hrightCD
    (fun w => (hdet w).2.1)
  calc
    ∫ w, g (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) z) ∂volume =
        ∫ u, g (GKEK.kolmogorovMul u z) ∂volume := hfirst
    _ = ∫ w, g w ∂volume := hsecond

private theorem krLemRepSmoothing_inv_mul_identity
    {d : ℕ} (a z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z
        (GKEK.kolmogorovInv (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) = a := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.ofLp_toLp]
    apply Prod.ext
    · module
    · module

private theorem krLemRepSmoothing_mul_inv_mul_identity
    {d : ℕ} (a z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul a (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext
    · module
    · module

private theorem krLemRepSmoothing_right_inv_mul_identity
    {d : ℕ} (z w : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul
        (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) w = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.ofLp_toLp]
    apply Prod.ext
    · module
    · module

private theorem krLemRepSmoothing_changeVariables
    {d : ℕ} (f ρ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    ∫ a, f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρ a ∂volume =
      ∫ w, f w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
  have h := krLemRepSmoothing_integral_inv_mul z
    (fun w => f w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)))
  have hfun : (fun a => f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) *
      ρ (GKEK.kolmogorovMul z
        (GKEK.kolmogorovInv (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)))) =
      fun a => f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρ a := by
    funext a
    rw [krLemRepSmoothing_inv_mul_identity]
  rw [← hfun]
  exact h

@[fun_prop] private theorem krLemRepSmoothing_phaseMk_contDiff
    {d : ℕ} : ContDiff ℝ ∞ (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  change ContDiff ℝ ∞ (e.symm : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
  exact e.symm.contDiff

@[fun_prop] private theorem krLemRepSmoothing_phaseQ_contDiff
    {d : ℕ} : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  change ContDiff ℝ ∞ (fun x => (e x).1)
  fun_prop

@[fun_prop] private theorem krLemRepSmoothing_phaseP_contDiff
    {d : ℕ} : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  change ContDiff ℝ ∞ (fun x => (e x).2)
  fun_prop

@[fun_prop] private theorem krLemRepSmoothing_groupMul_contDiff
    {d : ℕ} : ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul z.1 z.2) := by
  fun_prop [GKEK.kolmogorovMul, krLemRepSmoothing_phaseMk_contDiff,
    krLemRepSmoothing_phaseQ_contDiff, krLemRepSmoothing_phaseP_contDiff]

private theorem krLemRepSmoothing_groupMulInv_contDiff
    {d : ℕ} : ContDiff ℝ ∞
      (fun zw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        GKEK.kolmogorovMul zw.1 (GKEK.kolmogorovInv zw.2)) := by
  rcases groupJacobians (0, GKEK.Phase.mk 0 0) with
    ⟨_, _, _, _, _, hinvCD, _⟩
  have hpair : ContDiff ℝ ∞ (fun zw : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (zw.1, GKEK.kolmogorovInv zw.2)) :=
    contDiff_fst.prodMk (hinvCD.comp contDiff_snd)
  exact ContDiff.comp krLemRepSmoothing_groupMul_contDiff hpair

private theorem krLemRepSmoothing_measurePreserving_of_jacobian
    {d : ℕ} (T : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (hbij : Function.Bijective T) (hT : ContDiff ℝ ∞ T)
    (hdet : ∀ z, |LinearMap.det (fderiv ℝ T z).toLinearMap| = 1) :
    MeasurePreserving T (volume : Measure (ℝ × GKEK.Phase d)) volume := by
  have hdiff : ∀ z, HasFDerivWithinAt T (fderiv ℝ T z) Set.univ z := by
    intro z
    exact ((hT.differentiable (by norm_num) z).hasFDerivAt).hasFDerivWithinAt
  have hdet' : ∀ z, |(fderiv ℝ T z).det| = 1 := by
    intro z
    simpa using hdet z
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar (μ := volume) (s := Set.univ)
    (f := T) (f' := fun z => fderiv ℝ T z) MeasurableSet.univ
    (fun z _ => hdiff z) (Set.injOn_univ.mpr hbij.1)
  refine ⟨hT.continuous.measurable, ?_⟩
  simpa [Set.image_univ_of_surjective hbij.2, hdet'] using hmap

private theorem krLemRepSmoothing_invMul_measurePreserving
    {d : ℕ} (z : ℝ × GKEK.Phase d) :
    MeasurePreserving (fun w : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv w) z) volume volume := by
  rcases groupJacobians z with ⟨_, hright, hinv, _, hrightCD, hinvCD, hdet⟩
  have hinvMP := krLemRepSmoothing_measurePreserving_of_jacobian
    GKEK.kolmogorovInv hinv hinvCD (fun w => (hdet w).2.2)
  have hrightMP := krLemRepSmoothing_measurePreserving_of_jacobian
    (fun u => GKEK.kolmogorovMul u z) hright hrightCD (fun w => (hdet w).2.1)
  change MeasurePreserving ((fun u => GKEK.kolmogorovMul u z) ∘
    GKEK.kolmogorovInv) volume volume
  exact hrightMP.comp hinvMP

private theorem krLemRepSmoothing_scalarConvolution_contDiff
    {d : ℕ} (f ρ : ℝ × GKEK.Phase d → ℝ)
    (hf : Integrable f) (hfc : HasCompactSupport f)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) :
    ContDiff ℝ ∞ (fun z =>
      ∫ a, f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρ a ∂volume) := by
  classical
  let K : Set (ℝ × GKEK.Phase d) := tsupport f
  have hK : IsCompact K := hfc
  let f0 : ℝ × GKEK.Phase d → ℝ := hf.aestronglyMeasurable.mk f
  have hf0ae : f =ᵐ[volume] f0 := hf.aestronglyMeasurable.ae_eq_mk
  have hf0 : Integrable f0 := hf.congr hf0ae
  have hf0meas : Measurable f0 := hf.aestronglyMeasurable.measurable_mk
  let fplus : ℝ × GKEK.Phase d → ℝ := fun w => max (f0 w) 0
  let fminus : ℝ × GKEK.Phase d → ℝ := fun w => max (-f0 w) 0
  have hfplusMeas : Measurable fplus := by
    dsimp [fplus]
    fun_prop
  have hfminusMeas : Measurable fminus := by
    dsimp [fminus]
    fun_prop
  have hfplus : Integrable fplus := by
    apply Integrable.mono' (hf0.norm) hfplusMeas.aestronglyMeasurable
    filter_upwards with w
    dsimp [fplus]
    have hm : |max (f0 w) 0| ≤ |f0 w| := by
      by_cases h : f0 w ≤ 0
      · simp [max_eq_right h]
      · have h0 : 0 ≤ f0 w := le_of_not_ge h
        rw [max_eq_left h0, abs_of_nonneg h0]
    simpa only [Real.norm_eq_abs] using hm
  have hfminus : Integrable fminus := by
    apply Integrable.mono' (hf0.norm) hfminusMeas.aestronglyMeasurable
    filter_upwards with w
    dsimp [fminus]
    have hm : |max (-f0 w) 0| ≤ |f0 w| := by
      by_cases h : 0 ≤ f0 w
      · rw [max_eq_right (neg_nonpos.mpr h)]
        simp only [abs_zero, abs_of_nonneg h]
        exact h
      · have hneg : 0 ≤ -f0 w := le_of_lt (neg_pos.mpr (lt_of_not_ge h))
        rw [max_eq_left hneg, abs_of_nonneg hneg, abs_of_nonpos (le_of_not_ge h)]
    simpa only [Real.norm_eq_abs] using hm
  let qplus : ℝ × GKEK.Phase d → ℝ≥0∞ := fun w =>
    if w ∈ K then ENNReal.ofReal (fplus w) else (0 : ENNReal)
  let qminus : ℝ × GKEK.Phase d → ℝ≥0∞ := fun w =>
    if w ∈ K then ENNReal.ofReal (fminus w) else (0 : ENNReal)
  have hqplusMeas : Measurable qplus := by
    exact Measurable.ite hK.measurableSet
      (ENNReal.measurable_ofReal.comp hfplusMeas) measurable_const
  have hqminusMeas : Measurable qminus := by
    exact Measurable.ite hK.measurableSet
      (ENNReal.measurable_ofReal.comp hfminusMeas) measurable_const
  let μplus : Measure (ℝ × GKEK.Phase d) := volume.withDensity qplus
  let μminus : Measure (ℝ × GKEK.Phase d) := volume.withDensity qminus
  have hμplusUniv : μplus Set.univ < ⊤ := by
    change (volume.withDensity qplus) Set.univ < ⊤
    rw [withDensity_apply qplus MeasurableSet.univ]
    rw [setLIntegral_univ]
    have hle : (fun w => qplus w) ≤ fun w => ENNReal.ofReal (fplus w) := by
      intro w
      dsimp [qplus]
      split <;> simp
    exact (lintegral_mono hle).trans_lt hfplus.lintegral_lt_top
  have hμminusUniv : μminus Set.univ < ⊤ := by
    change (volume.withDensity qminus) Set.univ < ⊤
    rw [withDensity_apply qminus MeasurableSet.univ]
    rw [setLIntegral_univ]
    have hle : (fun w => qminus w) ≤ fun w => ENNReal.ofReal (fminus w) := by
      intro w
      dsimp [qminus]
      split <;> simp
    exact (lintegral_mono hle).trans_lt hfminus.lintegral_lt_top
  have hμplusK : μplus K ≠ ⊤ := by
    apply ne_of_lt ((measure_mono (by intro w hw; trivial : K ⊆ Set.univ)).trans_lt hμplusUniv)
  have hμminusK : μminus K ≠ ⊤ := by
    apply ne_of_lt ((measure_mono (by intro w hw; trivial : K ⊆ Set.univ)).trans_lt hμminusUniv)
  have hμplusSupport : μplus Kᶜ = 0 := by
    change (volume.withDensity qplus) Kᶜ = 0
    rw [withDensity_apply qplus (MeasurableSet.compl hK.measurableSet)]
    rw [← lintegral_indicator (MeasurableSet.compl hK.measurableSet)]
    rw [lintegral_eq_zero_iff
      (Measurable.indicator hqplusMeas (MeasurableSet.compl hK.measurableSet))]
    filter_upwards with w
    by_cases hw : w ∈ K <;> simp [qplus, hw]
  have hμminusSupport : μminus Kᶜ = 0 := by
    change (volume.withDensity qminus) Kᶜ = 0
    rw [withDensity_apply qminus (MeasurableSet.compl hK.measurableSet)]
    rw [← lintegral_indicator (MeasurableSet.compl hK.measurableSet)]
    rw [lintegral_eq_zero_iff
      (Measurable.indicator hqminusMeas (MeasurableSet.compl hK.measurableSet))]
    filter_upwards with w
    by_cases hw : w ∈ K <;> simp [qminus, hw]
  have hplusMem : ∀ᵐ w ∂μplus, w ∈ K := (ae_iff).2 hμplusSupport
  have hminusMem : ∀ᵐ w ∂μminus, w ∈ K := (ae_iff).2 hμminusSupport
  have hKernel : ContDiff ℝ ∞ (Function.uncurry (fun z w =>
      ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)))) := by
    exact hρ.comp krLemRepSmoothing_groupMulInv_contDiff
  have hplusSmooth : ContDiff ℝ ∞ (fun z =>
      ∫ w in K, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μplus) :=
    ContDiff.parametric_integral hK subset_rfl hμplusK hKernel
  have hminusSmooth : ContDiff ℝ ∞ (fun z =>
      ∫ w in K, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μminus) :=
    ContDiff.parametric_integral hK subset_rfl hμminusK hKernel
  have hplusFormula (z : ℝ × GKEK.Phase d) :
      ∫ w in K, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μplus =
        ∫ w in K, fplus w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
    calc
      _ = ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μplus :=
        (integral_eq_setIntegral hplusMem _).symm
      _ = ∫ w, (qplus w).toReal •
          ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
        change ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))
          ∂(volume.withDensity qplus) = _
        exact integral_withDensity_eq_integral_toReal_smul₀ hqplusMeas.aemeasurable
          (by
            filter_upwards with w
            by_cases hw : w ∈ K
            · simp [qplus, hw, ENNReal.ofReal_lt_top]
            · simp [qplus, hw]) _
      _ = ∫ w in K, fplus w *
          ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
        rw [← integral_indicator hK.measurableSet]
        apply integral_congr_ae
        filter_upwards with w
        by_cases hw : w ∈ K
        · have hp : 0 ≤ fplus w := le_max_right ..
          simp [qplus, hw, smul_eq_mul, ENNReal.toReal_ofReal hp]
        · simp [qplus, hw]
  have hminusFormula (z : ℝ × GKEK.Phase d) :
      ∫ w in K, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μminus =
        ∫ w in K, fminus w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
    calc
      _ = ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μminus :=
        (integral_eq_setIntegral hminusMem _).symm
      _ = ∫ w, (qminus w).toReal •
          ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
        change ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))
          ∂(volume.withDensity qminus) = _
        exact integral_withDensity_eq_integral_toReal_smul₀ hqminusMeas.aemeasurable
          (by
            filter_upwards with w
            by_cases hw : w ∈ K
            · simp [qminus, hw, ENNReal.ofReal_lt_top]
            · simp [qminus, hw]) _
      _ = ∫ w in K, fminus w *
          ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
        rw [← integral_indicator hK.measurableSet]
        apply integral_congr_ae
        filter_upwards with w
        by_cases hw : w ∈ K
        · have hp : 0 ≤ fminus w := le_max_right ..
          simp [qminus, hw, smul_eq_mul, ENNReal.toReal_ofReal hp]
        · simp [qminus, hw]
  have hρbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖ρ x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hρc.bddAbove_image hρ.continuous.norm.continuousOn
    refine ⟨max C 0, le_max_right .., ?_⟩
    intro x
    by_cases hx : x ∈ tsupport ρ
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left ..)
    · have : ρ x = 0 := by
        by_contra hn
        exact hx (subset_closure (Function.mem_support.mpr hn))
      simp [this]
  rcases hρbound with ⟨C, hC0, hC⟩
  have hkernelBound (z : ℝ × GKEK.Phase d) :
      ∀ᵐ w ∂volume, ‖ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))‖ ≤ C :=
    Filter.Eventually.of_forall fun w => hC _
  have hplusInt (z : ℝ × GKEK.Phase d) : Integrable (fun w =>
      fplus w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) volume :=
    hfplus.mul_bdd (by
      have hcont : Continuous (fun w =>
          ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) :=
        hKernel.continuous.comp (continuous_const.prodMk continuous_id)
      exact hcont.aestronglyMeasurable)
      (hkernelBound z)
  have hminusInt (z : ℝ × GKEK.Phase d) : Integrable (fun w =>
      fminus w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) volume :=
    hfminus.mul_bdd (by
      have hcont : Continuous (fun w =>
          ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) :=
        hKernel.continuous.comp (continuous_const.prodMk continuous_id)
      exact hcont.aestronglyMeasurable)
      (hkernelBound z)
  have hcombined (z : ℝ × GKEK.Phase d) :
      ∫ w in K, fplus w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume -
      ∫ w in K, fminus w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume =
      ∫ w, f0 w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
    have hplusK : IntegrableOn (fun w =>
        fplus w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) K volume :=
      (hplusInt z).integrableOn
    have hminusK : IntegrableOn (fun w =>
        fminus w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) K volume :=
      (hminusInt z).integrableOn
    rw [← integral_sub hplusK hminusK]
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards [hf0ae] with w hw0
    by_cases hw : w ∈ K
    · have hnonneg : 0 ≤ f w ∨ f w ≤ 0 := le_total 0 (f w)
      rcases hnonneg with hnonneg | hnonpos
      · simp only [Set.indicator_of_mem hw]
        dsimp [fplus, fminus]
        rw [← hw0]
        simp [max_eq_left hnonneg, max_eq_right (neg_nonpos.mpr hnonneg)]
      · have hneg : 0 ≤ -f w := neg_nonneg.mpr hnonpos
        simp only [Set.indicator_of_mem hw]
        dsimp [fplus, fminus]
        rw [← hw0]
        simp [max_eq_right hnonpos, max_eq_left hneg]
    · have hfw : f w = 0 := by
        by_contra hn
        exact hw (subset_closure (Function.mem_support.mpr hn))
      simp only [Set.indicator_of_notMem hw]
      rw [← hw0, hfw]
      simp
  have hchanged : (fun z => ∫ a, f (GKEK.kolmogorovMul
      (GKEK.kolmogorovInv a) z) * ρ a ∂volume) = fun z =>
      ∫ w, f w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
    funext z
    exact krLemRepSmoothing_changeVariables f ρ z
  rw [hchanged]
  have hreal (z : ℝ × GKEK.Phase d) :
      ∫ w, f w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume =
      ∫ w, f0 w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
    apply integral_congr_ae
    filter_upwards [hf0ae] with w hw
    simp [hw]
  have hrealFun : (fun z => ∫ w, f w *
      ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume) =
      fun z => ∫ w, f0 w *
        ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
    funext z
    exact hreal z
  rw [hrealFun]
  have hfinal : (fun z => ∫ w, f0 w *
      ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume) =
      fun z => (∫ w in K, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μplus) -
        (∫ w in K, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μminus) := by
    funext z
    rw [hplusFormula z, hminusFormula z]
    exact (hcombined z).symm
  rw [hfinal]
  exact hplusSmooth.sub hminusSmooth

private theorem krLemRepSmoothing_posCoordinate_integrable
    {d : ℕ} (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hF : Integrable F) (i : Fin d) :
    Integrable (fun z => (F z).ofLp i) := by
  let F0 : ℝ × GKEK.Phase d → GKEK.Pos d := hF.aestronglyMeasurable.mk F
  have hF0meas : Measurable F0 := hF.aestronglyMeasurable.measurable_mk
  have hcoordMeas : Measurable (fun z => (F0 z).ofLp i) := by
    dsimp [F0]
    fun_prop
  have hcoordAE : (fun z => (F z).ofLp i) =ᵐ[volume]
      (fun z => (F0 z).ofLp i) := by
    filter_upwards [hF.aestronglyMeasurable.ae_eq_mk] with z hz
    rw [hz]
  apply Integrable.mono' hF.norm
    (hcoordMeas.aestronglyMeasurable.congr hcoordAE.symm)
  filter_upwards with z
  exact PiLp.norm_apply_le (F z) i

private theorem krLemRepSmoothing_posCoordinate_hasCompactSupport
    {d : ℕ} (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hFc : HasCompactSupport F) (i : Fin d) :
    HasCompactSupport (fun z => (F z).ofLp i) := by
  apply HasCompactSupport.of_support_subset_isCompact hFc
  intro z hz
  apply subset_closure
  apply Function.mem_support.mpr
  intro hzero
  apply hz
  simp [hzero]

private theorem krLemRepSmoothing_vectorConvolution_contDiff
    {d : ℕ} (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hF : Integrable F) (hFc : HasCompactSupport F)
    (ρs : ℝ × GKEK.Phase d → ℝ) (hρs : ContDiff ℝ ∞ ρs)
    (hρc : HasCompactSupport ρs) :
    ContDiff ℝ ∞ (fun z =>
      ∫ a, ρs a • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) := by
  classical
  have hρbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖ρs x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hρc.bddAbove_image hρs.continuous.norm.continuousOn
    refine ⟨max C 0, le_max_right .., ?_⟩
    intro x
    by_cases hx : x ∈ tsupport ρs
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left ..)
    · have hx0 : ρs x = 0 := by
        by_contra hn
        exact hx (subset_closure (Function.mem_support.mpr hn))
      simp [hx0]
  rcases hρbound with ⟨C, _, hC⟩
  let e : GKEK.Pos d ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hpi : ContDiff ℝ ∞ (fun z => e
      (∫ a, ρs a • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume)) := by
    apply contDiff_pi.mpr
    intro i
    have hcoordInt := krLemRepSmoothing_posCoordinate_integrable F hF i
    have hcoordCompact := krLemRepSmoothing_posCoordinate_hasCompactSupport F hFc i
    have hcoordSmooth := krLemRepSmoothing_scalarConvolution_contDiff
      (fun w => (F w).ofLp i) ρs hcoordInt hcoordCompact hρs hρc
    have hT := krLemRepSmoothing_invMul_measurePreserving (d := d)
    have hFcomp (z : ℝ × GKEK.Phase d) :
        Integrable (fun a => F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) :=
      (hT z).integrable_comp hF.aestronglyMeasurable |>.2 hF
    have hGint (z : ℝ × GKEK.Phase d) : Integrable (fun a =>
        ρs a • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) :=
      (hFcomp z).bdd_smul C hρs.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun a => hC a)
    let L : GKEK.Pos d →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    have hcoord (z : ℝ × GKEK.Phase d) :
        (e (∫ a, ρs a • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume)) i =
        ∫ a, (F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)).ofLp i * ρs a ∂volume := by
      calc
        _ = L (∫ a, ρs a • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) := rfl
        _ = ∫ a, L (ρs a • F
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) ∂volume :=
          (L.integral_comp_comm (hGint z)).symm
        _ = ∫ a, ρs a *
            (F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)).ofLp i ∂volume := by
          apply integral_congr_ae
          filter_upwards with a
          simp [L, ContinuousLinearMap.comp_apply, e,
            PiLp.continuousLinearEquiv_apply, smul_eq_mul]
        _ = ∫ a, (F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)).ofLp i *
            ρs a ∂volume := by
          apply integral_congr_ae
          filter_upwards with a
          ring
    have hcoordEq : (fun z => (e
        (∫ a, ρs a • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume)) i) =
        fun z => ∫ a, (F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)).ofLp i *
          ρs a ∂volume := by
      funext z
      exact hcoord z
    rw [hcoordEq]
    exact hcoordSmooth
  have hresult := e.symm.contDiff.comp hpi
  convert hresult using 1
  funext z
  exact e.symm_apply_apply _

private theorem krLemRepSmoothing_measureConvolution_contDiff
    {d : ℕ} (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m]
    (hmcompact : IsCompact m.support) (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun z =>
      ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m) := by
  have hKernel : ContDiff ℝ ∞ (Function.uncurry (fun z w =>
      ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)))) :=
    hρ.comp krLemRepSmoothing_groupMulInv_contDiff
  have hparam : ContDiff ℝ ∞ (fun z =>
      ∫ w in m.support, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m) :=
    ContDiff.parametric_integral hmcompact subset_rfl
      (measure_ne_top m m.support) hKernel
  have hmem : ∀ᵐ w ∂m, w ∈ m.support := Measure.support_mem_ae
  have heq : (fun z =>
      ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m) =
      fun z => ∫ w in m.support,
        ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m := by
    funext z
    exact integral_eq_setIntegral hmem _
  rw [heq]
  exact hparam

private theorem krLemRepSmoothing_dilation_inverse
    {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation δ hδ
        (GKEK.kineticDilation δ⁻¹ (by positivity) z) = z := by
  apply Prod.ext
  · simp only [GKEK.kineticDilation]
    have hpow : δ ^ 2 * δ⁻¹ ^ 2 = 1 := by field_simp [hδ.ne']
    rw [← mul_assoc, hpow, one_mul]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kineticDilation, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext
    · rw [smul_smul]
      have hpow : δ ^ 3 * δ⁻¹ ^ 3 = 1 := by field_simp [hδ.ne']
      rw [hpow, one_smul]
    · simp [smul_smul, mul_inv_cancel₀ hδ.ne']

private theorem krLemRepSmoothing_dilation_contDiff
    {d : ℕ} (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      GKEK.kineticDilation r hr z) := by
  change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
    (r ^ 2 * z.1, GKEK.Phase.mk (r ^ 3 • z.2.q) (r • z.2.p)))
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (e z.2).1)
    fun_prop
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (e z.2).2)
    fun_prop
  have hphase : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      GKEK.Phase.mk (r ^ 3 • z.2.q) (r • z.2.p)) :=
    krLemRepSmoothing_phaseMk_contDiff.comp
      ((ContDiff.const_smul _ hq).prodMk (ContDiff.const_smul _ hp))
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => r ^ 2 * z.1) := by
    fun_prop
  exact htime.prodMk hphase

private theorem krLemRepSmoothing_scaledMollifier
    {d : ℕ} (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρsmooth : ContDiff ℝ ∞ ρ) (hρcompact : HasCompactSupport ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      Real.rpow δ (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
    HasCompactSupport ρδ ∧ ContDiff ℝ ∞ ρδ := by
  let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
  have hD := krLemRepSmoothing_dilation_contDiff (d := d) δ⁻¹ (by positivity)
  have hK : IsCompact
      (GKEK.kineticDilation δ hδ '' tsupport ρ) :=
    hρcompact.image
      (krLemRepSmoothing_dilation_contDiff (d := d) δ hδ).continuous
  have hsupport : Function.support ρδ ⊆
      GKEK.kineticDilation δ hδ '' tsupport ρ := by
    intro z hz
    have hz0 : ρδ z ≠ 0 := Function.mem_support.mp hz
    change Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z) ≠ 0 at hz0
    have hρz : ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z) ≠ 0 := by
      exact (mul_ne_zero_iff.mp hz0).2
    have hz' : GKEK.kineticDilation δ⁻¹ (by positivity) z ∈ tsupport ρ :=
      subset_closure (Function.mem_support.mpr hρz)
    refine ⟨GKEK.kineticDilation δ⁻¹ (by positivity) z, hz', ?_⟩
    exact krLemRepSmoothing_dilation_inverse δ hδ z
  have hcompact : HasCompactSupport ρδ :=
    HasCompactSupport.of_support_subset_isCompact hK hsupport
  have hsmooth : ContDiff ℝ ∞ ρδ := by
    change ContDiff ℝ ∞ (fun z =>
      Real.rpow δ (-(4 * (d : ℝ) + 2)) •
        ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z))
    exact ContDiff.const_smul _ (hρsmooth.comp hD)
  change HasCompactSupport ρδ ∧ ContDiff ℝ ∞ ρδ
  exact ⟨hcompact, hsmooth⟩

private theorem krLemRepSmoothing_groupMollify_hasCompactSupport
    {d : ℕ} (f ρ : ℝ × GKEK.Phase d → ℝ)
    (hfcompact : HasCompactSupport f) (hρcompact : HasCompactSupport ρ) :
    HasCompactSupport (fun z =>
      ∫ a, f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρ a ∂volume) := by
  let K : Set (ℝ × GKEK.Phase d) :=
    (fun ab : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul ab.1 ab.2) '' (tsupport ρ ×ˢ tsupport f)
  have hK : IsCompact K := by
    apply (hρcompact.prod hfcompact).image
    exact krLemRepSmoothing_groupMul_contDiff.continuous
  have hsupport : Function.support (fun z =>
      ∫ a, f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρ a ∂volume) ⊆ K := by
    intro z hz
    by_contra hzK
    have hzero : (fun a =>
        f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρ a) =ᵐ[volume] 0 := by
      filter_upwards with a
      by_cases hρa : ρ a = 0
      · simp [hρa]
      · by_cases hfa : f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) = 0
        · simp [hfa]
        · have haρ : a ∈ tsupport ρ :=
            subset_closure (Function.mem_support.mpr hρa)
          have haf : GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ tsupport f :=
            subset_closure (Function.mem_support.mpr hfa)
          have hzmem : z ∈ K := by
            refine ⟨(a, GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z),
              ⟨haρ, haf⟩, ?_⟩
            exact krLemRepSmoothing_mul_inv_mul_identity a z
          exact False.elim (hzK hzmem)
    have hval := integral_eq_zero_of_ae hzero
    exact (Function.mem_support.mp hz) hval
  exact HasCompactSupport.of_support_subset_isCompact hK hsupport

private theorem krLemRepSmoothing_vectorMollify_hasCompactSupport
    {d : ℕ} (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hFc : HasCompactSupport F)
    (hρc : HasCompactSupport ρ) :
    HasCompactSupport (fun z =>
      ∫ a, ρ a • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) := by
  let K : Set (ℝ × GKEK.Phase d) :=
    (fun ab : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul ab.1 ab.2) '' (tsupport ρ ×ˢ tsupport F)
  have hK : IsCompact K := by
    apply (hρc.prod hFc).image
    exact krLemRepSmoothing_groupMul_contDiff.continuous
  have hsupport : Function.support (fun z =>
      ∫ a, ρ a • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) ⊆ K := by
    intro z hz
    by_contra hzK
    have hzero : (fun a =>
        ρ a • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) =ᵐ[volume] 0 := by
      filter_upwards with a
      by_cases hρa : ρ a = 0
      · simp [hρa]
      · by_cases hFa : F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) = 0
        · simp [hFa]
        · have haρ : a ∈ tsupport ρ :=
            subset_closure (Function.mem_support.mpr hρa)
          have haf : GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ tsupport F :=
            subset_closure (Function.mem_support.mpr hFa)
          have hmul : ρ a •
              F (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ≠ 0 := by
            intro h
            rcases smul_eq_zero.mp h with hzero | hzero
            · exact hρa hzero
            · exact hFa hzero
          have hzmem : z ∈ K := by
            refine ⟨(a, GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z),
              ⟨haρ, haf⟩, ?_⟩
            exact krLemRepSmoothing_mul_inv_mul_identity a z
          exact False.elim (hzK hzmem)
    have hval := integral_eq_zero_of_ae hzero
    exact (Function.mem_support.mp hz) hval
  exact HasCompactSupport.of_support_subset_isCompact hK hsupport

private theorem krLemRepSmoothing_measureMollify_hasCompactSupport
    {d : ℕ} (m : Measure (ℝ × GKEK.Phase d))
    (hmcompact : IsCompact m.support) (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρc : HasCompactSupport ρ) :
    HasCompactSupport (fun z =>
      ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m) := by
  let K : Set (ℝ × GKEK.Phase d) :=
    (fun ab : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul ab.1 ab.2) '' (tsupport ρ ×ˢ m.support)
  have hK : IsCompact K := by
    apply (hρc.prod hmcompact).image
    exact krLemRepSmoothing_groupMul_contDiff.continuous
  have hsupport : Function.support (fun z =>
      ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m) ⊆ K := by
    intro z hz
    by_contra hzK
    have hzero : (fun w =>
        ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) =ᵐ[m] 0 := by
      filter_upwards [Measure.support_mem_ae (μ := m)] with w hw
      by_cases hρw : ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) = 0
      · simp [hρw]
      · have hzρ : GKEK.kolmogorovMul z (GKEK.kolmogorovInv w) ∈ tsupport ρ :=
          subset_closure (Function.mem_support.mpr hρw)
        have hzm : z ∈ K := by
          refine ⟨(GKEK.kolmogorovMul z (GKEK.kolmogorovInv w), w),
            ⟨hzρ, hw⟩, ?_⟩
          exact krLemRepSmoothing_right_inv_mul_identity z w
        exact False.elim (hzK hzm)
    have hval := integral_eq_zero_of_ae hzero
    exact (Function.mem_support.mp hz) hval
  exact HasCompactSupport.of_support_subset_isCompact hK hsupport

private theorem krLemRepSmoothing_regularities
    {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ)
    (m : Measure (ℝ × GKEK.Phase d))
    (hf : Integrable f) (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (hcF₂ : HasCompactSupport F₂) [IsFiniteMeasure m]
    (hcm : IsCompact m.support) (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρsmooth : ContDiff ℝ ∞ ρ) (hρcompact : HasCompactSupport ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      Real.rpow δ (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
    let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', f (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
    let F₁δ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      ∫ z', ρδ z' • F₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
    let F₂δ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', F₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
    let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m
    HasCompactSupport fδ ∧ HasCompactSupport F₁δ ∧ HasCompactSupport F₂δ ∧
      HasCompactSupport mδ ∧ ContDiff ℝ ∞ fδ ∧ ContDiff ℝ ∞ F₁δ ∧
      ContDiff ℝ ∞ F₂δ ∧ ContDiff ℝ ∞ mδ := by
  classical
  let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
  let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', f (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
  let F₁δ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    ∫ z', ρδ z' • F₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
  let F₂δ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', F₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
  let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m
  have hρfacts : HasCompactSupport ρδ ∧ ContDiff ℝ ∞ ρδ := by
    simpa [ρδ] using krLemRepSmoothing_scaledMollifier ρ hρsmooth hρcompact δ hδ
  rcases hρfacts with ⟨hρδcompact, hρδsmooth⟩
  have hfδcompact := krLemRepSmoothing_groupMollify_hasCompactSupport
    f ρδ hcf hρδcompact
  have hF₁δcompact := krLemRepSmoothing_vectorMollify_hasCompactSupport
    F₁ ρδ hcF₁ hρδcompact
  have hF₂δcompact := krLemRepSmoothing_groupMollify_hasCompactSupport
    F₂ ρδ hcF₂ hρδcompact
  have hmδcompact := krLemRepSmoothing_measureMollify_hasCompactSupport
    m hcm ρδ hρδcompact
  have hfδsmooth := krLemRepSmoothing_scalarConvolution_contDiff
    f ρδ hf hcf hρδsmooth hρδcompact
  have hF₁δsmooth := krLemRepSmoothing_vectorConvolution_contDiff
    F₁ hF₁ hcF₁ ρδ hρδsmooth hρδcompact
  have hF₂δsmooth := krLemRepSmoothing_scalarConvolution_contDiff
    F₂ ρδ hF₂ hcF₂ hρδsmooth hρδcompact
  have hmδsmooth := krLemRepSmoothing_measureConvolution_contDiff
    m hcm ρδ hρδsmooth
  change HasCompactSupport fδ ∧ HasCompactSupport F₁δ ∧ HasCompactSupport F₂δ ∧
      HasCompactSupport mδ ∧ ContDiff ℝ ∞ fδ ∧ ContDiff ℝ ∞ F₁δ ∧
      ContDiff ℝ ∞ F₂δ ∧ ContDiff ℝ ∞ mδ
  exact ⟨hfδcompact, hF₁δcompact, hF₂δcompact, hmδcompact,
    hfδsmooth, hF₁δsmooth, hF₂δsmooth, hmδsmooth⟩

private instance instKrLemRepSmoothingDiffTimePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instKrLemRepSmoothingDiffTimePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private instance instKrLemRepSmoothingDiffPhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instKrLemRepSmoothingDiffPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem krLemRepSmoothing_weightedLineIntegral_hasDerivAt
    {d : ℕ} {K : Set (ℝ × GKEK.Phase d)} (hK : IsCompact K)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : IntegrableOn f K volume)
    (k : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ)
    (hk : ContDiff ℝ 2 (Function.uncurry k))
    (z v : ℝ × GKEK.Phase d) :
    HasDerivAt (fun t : ℝ => ∫ w in K, f w * k (z + t • v) w ∂volume)
      (∫ w in K, f w * fderiv ℝ (fun x => k x w) z v ∂volume) 0 := by
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict K
  let F : ℝ → (ℝ × GKEK.Phase d) → ℝ := fun t w => f w * k (z + t • v) w
  let F' : ℝ → (ℝ × GKEK.Phase d) → ℝ := fun t w =>
    f w * fderiv ℝ (fun x => k x w) (z + t • v) v
  have hKfun : Continuous (fun w => k z w) := by
    have hpair : Continuous (fun w : ℝ × GKEK.Phase d => (z, w)) := by
      fun_prop
    exact hk.continuous.comp hpair
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image hKfun.norm.continuousOn
  let C₀' := max C₀ 0
  have hKbound : ∀ w ∈ K, ‖k z w‖ ≤ C₀' := by
    intro w hw
    exact (hC₀ ⟨w, hw, rfl⟩).trans (le_max_left ..)
  have hk2 : ContDiffOn ℝ 2 (Function.uncurry k) Set.univ := by
    simpa using hk.contDiffOn
  have hk2' : ContDiffOn ℝ 2 (Function.uncurry k) (Set.univ ×ˢ Set.univ) := by
    simpa using hk2
  have hkderiv : ContDiffOn ℝ 1
      (fun xw => fderiv ℝ (fun x => k x xw.2) xw.1) (Set.univ ×ˢ Set.univ) := by
    exact hk2'.fderiv_left isOpen_univ
  have hkderivCont : Continuous
      (fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        fderiv ℝ (fun x => k x xw.2) xw.1 v) := by
    have hcont := hkderiv.continuousOn
    have hcont' : Continuous (fun xw :
        (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          fderiv ℝ (fun x => k x xw.2) xw.1) := by
      have hcont'' : ContinuousOn
          (fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
            fderiv ℝ (fun x => k x xw.2) xw.1) Set.univ := by
        simpa using hcont
      exact continuousOn_univ.mp hcont''
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hcont'
  let A : Set (ℝ × (ℝ × GKEK.Phase d)) := Set.Icc (-1 : ℝ) 1 ×ˢ K
  have hA : IsCompact A := isCompact_Icc.prod hK
  let T : ℝ × (ℝ × GKEK.Phase d) →
      (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) :=
    fun tw => (z + tw.1 • v, tw.2)
  have hT : Continuous T := by fun_prop
  have hTA : IsCompact (T '' A) := hA.image hT
  obtain ⟨C₁, hC₁⟩ := hTA.bddAbove_image hkderivCont.norm.continuousOn
  let C₁' := max C₁ 0
  have hD_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ w ∈ K,
      ‖fderiv ℝ (fun x => k x w) (z + t • v) v‖ ≤ C₁' := by
    intro t ht w hw
    have hmem : (z + t • v, w) ∈ T '' A := by
      refine ⟨(t, w), ⟨ht, hw⟩, ?_⟩
      rfl
    exact (hC₁ ⟨(z + t • v, w), hmem, rfl⟩).trans (le_max_left ..)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    filter_upwards with t
    have hpair : Continuous (fun w : ℝ × GKEK.Phase d => (z + t • v, w)) := by
      fun_prop
    have hcont : Continuous (fun w => k (z + t • v) w) := hk.continuous.comp hpair
    exact hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hF_int : Integrable (F 0) μ := by
    have hI : Integrable (fun w => f w * k z w) (volume.restrict K) := by
      apply hf.mul_bdd hKfun.aestronglyMeasurable
      filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
      exact hKbound w hw
    simpa [F, μ] using hI
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have hcont : Continuous (fun w =>
        fderiv ℝ (fun x => k x w) z v) := by
      have hpair : Continuous (fun w : ℝ × GKEK.Phase d => (z, w)) := by
        fun_prop
      exact hkderivCont.comp hpair
    have hmeas : AEStronglyMeasurable
        (fun w => f w * fderiv ℝ (fun x => k x w) z v) (volume.restrict K) :=
      hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    simpa [F', μ] using hmeas
  have h_bound : ∀ᵐ w ∂μ, ∀ t ∈ Set.Ioo (-1) 1, ‖F' t w‖ ≤ ‖f w‖ * C₁' := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
    intro t ht
    have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    change ‖f w * fderiv ℝ (fun x => k x w) (z + t • v) v‖ ≤ _
    calc
      _ = ‖f w‖ * ‖fderiv ℝ (fun x => k x w) (z + t • v) v‖ := norm_mul _ _
      _ ≤ ‖f w‖ * C₁' := mul_le_mul_of_nonneg_left (hD_bound t ht' w hw) (norm_nonneg _)
  have h_bound_integrable : Integrable (fun w => ‖f w‖ * C₁') μ := by
    change Integrable (fun w => ‖f w‖ * C₁') (volume.restrict K)
    exact hf.norm.mul_const C₁'
  have h_diff : ∀ᵐ w ∂μ, ∀ t ∈ Set.Ioo (-1) 1,
      HasDerivAt (F · w) (F' t w) t := by
    filter_upwards with w
    intro t ht
    have hcurve : HasDerivAt (fun s : ℝ => z + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add z
    have hslice : DifferentiableAt ℝ (fun x => k x w) (z + t • v) := by
      have hcd : ContDiff ℝ 1 (fun x => k x w) := by
        have hmap : ContDiff ℝ 1 (fun x : ℝ × GKEK.Phase d => (x, w)) := by
          fun_prop
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using
          hk.of_le (by norm_num) |>.comp hmap
      exact hcd.differentiable (by norm_num) _
    have hcomp := hslice.hasFDerivAt.comp_hasDerivAt t hcurve
    have hmul := hcomp.const_mul (f w)
    simpa [F, F', mul_comm] using hmul
  have hs : Set.Ioo (-1) 1 ∈ 𝓝 (0 : ℝ) := by
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (μ := μ) (x₀ := (0 : ℝ)) (s := Set.Ioo (-1) 1)
    (bound := fun w => ‖f w‖ * C₁') hs hF_meas hF_int hF'_meas h_bound
    h_bound_integrable h_diff
  simpa [F, F', μ] using hderiv.2

private theorem krLemRepSmoothing_weightedLineIntegral_hasDerivAtAt
    {d : ℕ} {K : Set (ℝ × GKEK.Phase d)} (hK : IsCompact K)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : IntegrableOn f K volume)
    (k : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ)
    (hk : ContDiff ℝ 2 (Function.uncurry k))
    (z v : ℝ × GKEK.Phase d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ w in K, f w * k (z + s • v) w ∂volume)
      (∫ w in K, f w * fderiv ℝ (fun x => k x w) (z + t • v) v ∂volume) t := by
  let H : ℝ → ℝ := fun r => ∫ w in K, f w * k ((z + t • v) + r • v) w ∂volume
  have h0 := krLemRepSmoothing_weightedLineIntegral_hasDerivAt hK f hf k hk
    (z + t • v) v
  have hshift := h0.comp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
  have hfun : (fun s : ℝ => ∫ w in K, f w * k ((z + t • v) + (s - t) • v) w ∂volume) =
      fun s => ∫ w in K, f w * k (z + s • v) w ∂volume := by
    funext s
    apply integral_congr_ae
    filter_upwards with w
    congr 2
    module
  have hshift' : HasDerivAt (fun s : ℝ => ∫ w in K,
      f w * k ((z + t • v) + (s - t) • v) w ∂volume)
      (∫ w in K, f w * fderiv ℝ (fun x => k x w) (z + t • v) v ∂volume) t := by
    simpa [H, Function.comp_def] using hshift
  exact hshift'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => (congrFun hfun s).symm)

private theorem krLemRepSmoothing_weightedLineIntegral_hasSecondDerivAt
    {d : ℕ} {K : Set (ℝ × GKEK.Phase d)} (hK : IsCompact K)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : IntegrableOn f K volume)
    (k : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ)
    (hk : ContDiff ℝ ∞ (Function.uncurry k))
    (z v : ℝ × GKEK.Phase d) :
    HasDerivAt
      (fun t => deriv (fun s : ℝ => ∫ w in K, f w * k (z + s • v) w ∂volume) t)
      (∫ w in K, f w * fderiv ℝ
        (fun x => fderiv ℝ (fun y => k y w) x v) z v ∂volume) 0 := by
  let k₁ : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ :=
    fun x w => fderiv ℝ (fun y => k y w) x v
  have hk₃ : ContDiff ℝ 3 (Function.uncurry k) :=
    hk.of_le (by norm_num : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hk₃On : ContDiffOn ℝ 3 (Function.uncurry k) (Set.univ ×ˢ Set.univ) := by
    simpa using hk₃.contDiffOn
  have hkDerivOn : ContDiffOn ℝ 2
      (fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        fderiv ℝ (fun x => k x xw.2) xw.1) (Set.univ ×ˢ Set.univ) :=
    hk₃On.fderiv_left isOpen_univ
  have hk₁On : ContDiffOn ℝ 2 (Function.uncurry k₁) (Set.univ ×ˢ Set.univ) := by
    let hEval : (ℝ × GKEK.Phase d →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    have hcomp := hkDerivOn.continuousLinearMap_comp hEval
    have hfun : Function.uncurry k₁ =
        hEval ∘ fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          fderiv ℝ (fun x => k x xw.2) xw.1 := by
      funext xw
      dsimp [Function.uncurry, Function.comp_def, k₁, hEval]
    rw [hfun]
    exact hcomp
  have hk₁ : ContDiff ℝ 2 (Function.uncurry k₁) := by
    exact contDiffOn_univ.mp (by simpa using hk₁On)
  let I : ℝ → ℝ := fun t => ∫ w in K, f w * k (z + t • v) w ∂volume
  let J : ℝ → ℝ := fun t => ∫ w in K, f w * k₁ (z + t • v) w ∂volume
  have hfirst : (fun t => deriv I t) = J := by
    funext t
    have ht := krLemRepSmoothing_weightedLineIntegral_hasDerivAtAt
      hK f hf k (hk.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) z v t
    simpa [I, J, k₁] using ht.deriv
  have hJ := krLemRepSmoothing_weightedLineIntegral_hasDerivAt hK f hf k₁ hk₁ z v
  have hsecond : HasDerivAt (fun t => deriv I t)
      (∫ w in K, f w * fderiv ℝ (fun x => k₁ x w) z v ∂volume) 0 := by
    apply hJ.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t => congrFun hfirst t
  simpa [I, k₁] using hsecond

private theorem krLemRepSmoothing_integral_eq_setIntegral_of_supported {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hfc : HasCompactSupport f)
    (g : ℝ × GKEK.Phase d → ℝ) :
    ∫ w, f w * g w ∂volume = ∫ w in tsupport f, f w * g w ∂volume := by
  rw [← integral_indicator hfc.measurableSet]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ tsupport f
  · simp [Set.indicator_of_mem hw]
  · have hfw : f w = 0 := by
      by_contra hn
      exact hw (subset_closure (Function.mem_support.mpr hn))
    simp [Set.indicator_of_notMem hw, hfw]

private theorem krLemRepSmoothing_gradient_reflection {d : ℕ}
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ 1 f) (c x : GKEK.Pos d) :
    gradient (fun y => f (c - y)) x = -gradient f (c - x) := by
  let R : GKEK.Pos d → GKEK.Pos d := fun y => c - y
  have hR : DifferentiableAt ℝ R x := by fun_prop
  have hf' : DifferentiableAt ℝ f (R x) :=
    hf.differentiable (by norm_num) (R x)
  have hcomp := fderiv_comp x hf' hR
  have hRderiv : fderiv ℝ R x = -ContinuousLinearMap.id ℝ (GKEK.Pos d) := by
    change fderiv ℝ (fun y : GKEK.Pos d => c - y) x = -ContinuousLinearMap.id ℝ _
    rw [show (fun y : GKEK.Pos d => c - y) = fun y => c + -y by
      funext y
      simp [sub_eq_add_neg]]
    rw [fderiv_const_add, fderiv_fun_neg, fderiv_fun_id]
  change (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      (fderiv ℝ (f ∘ R) x) = _
  rw [hcomp, hRderiv]
  simp [gradient, R]

private theorem krLemRepSmoothing_laplacian_reflection {d : ℕ}
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ 2 f) (c x : GKEK.Pos d) :
    Δ (fun y => f (c - y)) x = Δ f (c - x) := by
  let g : GKEK.Pos d → ℝ := fun y => f (c + y)
  let L : GKEK.Pos d →L[ℝ] GKEK.Pos d := -ContinuousLinearMap.id ℝ (GKEK.Pos d)
  have hg : ContDiff ℝ 2 g := by
    exact hf.comp (contDiff_const.add contDiff_id)
  have hcomp := L.iteratedFDeriv_comp_right hg x (i := 2) (by norm_num)
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i hi
  let e := (stdOrthonormalBasis ℝ (GKEK.Pos d)) i
  have hraw := congrArg (fun T => T ![e, e]) hcomp
  have htuple : (fun j : Fin 2 => -![e, e] j) = ![-e, -e] := by
    ext j
    fin_cases j <;> simp
  have hraw' : (iteratedFDeriv ℝ 2 (g ∘ L) x) ![e, e] =
      (iteratedFDeriv ℝ 2 g (L x)) ![-e, -e] := by
    simpa [L, ContinuousMultilinearMap.compContinuousLinearMap_apply, htuple] using hraw
  have htuple' : ![-e, -e] = (fun _ : Fin 2 => -e) := by
    ext j
    fin_cases j <;> simp
  have htuple'' : ![e, e] = (fun _ : Fin 2 => e) := by
    ext j
    fin_cases j <;> simp
  have hdouble : (iteratedFDeriv ℝ 2 g (L x)) ![-e, -e] =
      (iteratedFDeriv ℝ 2 g (L x)) ![e, e] := by
    have hmul := (iteratedFDeriv ℝ 2 g (L x)).map_smul_univ
      (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => e)
    rw [htuple', htuple'']
    simpa using hmul
  -- The two minus signs from the reflection cancel in the second derivative.
  rw [hdouble] at hraw'
  have hfun : (fun y : GKEK.Pos d => f (c - y)) = g ∘ L := by
    funext y
    simp [g, L, sub_eq_add_neg]
  have htrans : iteratedFDeriv ℝ 2 g (-x) =
      iteratedFDeriv ℝ 2 f (c - x) := by
    simpa [g, sub_eq_add_neg] using
      congrFun (iteratedFDeriv_comp_add_left' (𝕜 := ℝ) (f := f) 2 c) (-x)
  have hraw'' : (iteratedFDeriv ℝ 2 (g ∘ L) x) ![e, e] =
      (iteratedFDeriv ℝ 2 f (c - x)) ![e, e] := by
    calc
      _ = (iteratedFDeriv ℝ 2 g (L x)) ![e, e] := hraw'
      _ = (iteratedFDeriv ℝ 2 g (-x)) ![e, e] := by simp [L]
      _ = (iteratedFDeriv ℝ 2 f (c - x)) ![e, e] := by rw [htrans]
  rw [← hfun] at hraw''
  simpa [e] using hraw''

private theorem krLemRepSmoothing_derivShear {d : ℕ}
    (f : ℝ × GKEK.Pos d → ℝ) (t : ℝ) (q c : GKEK.Pos d)
    (hf : DifferentiableAt ℝ f (t, q)) :
    deriv (fun s => f (s, q + (s - t) • c)) t =
      deriv (fun s => f (s, q)) t +
        inner ℝ c (gradient (fun y => f (t, y)) q) := by
  have hcurve : HasDerivAt (fun s : ℝ => (s, q + (s - t) • c)) (1, c) t := by
    have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using ht.sub_const t
    have hq : HasDerivAt (fun s : ℝ => q + (s - t) • c) c t := by
      convert (hshift.smul_const c).const_add q using 1
      simp
    exact ht.prodMk hq
  have htotal : HasDerivAt (fun s => f (s, q + (s - t) • c))
      (fderiv ℝ f (t, q) (1, c)) t := by
    have hpoint : (t, q + (t - t) • c) = (t, q) := by simp
    have hfCurve : DifferentiableAt ℝ f (t, q + (t - t) • c) := by
      rw [hpoint]
      exact hf
    have hcomp := hfCurve.hasFDerivAt.comp_hasDerivAt t hcurve
    convert hcomp using 1 <;> simp [Function.comp_def]
  have htimeCurve : HasDerivAt (fun s : ℝ => (s, q)) (1, 0) t := by
    exact (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
  have htime := hf.hasFDerivAt.comp_hasDerivAt t htimeCurve
  have htime' : deriv (fun s => f (s, q)) t = fderiv ℝ f (t, q) (1, 0) := by
    simpa [Function.comp_def] using htime.deriv
  have hqCurve : HasFDerivAt (fun y : GKEK.Pos d => (t, y))
      (ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] ℝ)
        (ContinuousLinearMap.id ℝ (GKEK.Pos d))) q := by
    exact (hasFDerivAt_const t q).prodMk (hasFDerivAt_id q)
  have hq := HasFDerivAt.comp q hf.hasFDerivAt hqCurve
  have hqFD : fderiv ℝ (fun y : GKEK.Pos d => f (t, y)) q =
      fderiv ℝ f (t, q) ∘SL
        ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] ℝ)
          (ContinuousLinearMap.id ℝ (GKEK.Pos d)) := by
    simpa [Function.comp_def] using hq.fderiv
  have hgrad : inner ℝ c (gradient (fun y => f (t, y)) q) =
      fderiv ℝ f (t, q) (0, c) := by
    rw [real_inner_comm, inner_gradient_left, hqFD]
    simp [ContinuousLinearMap.comp_apply]
  calc
    deriv (fun s => f (s, q + (s - t) • c)) t =
        fderiv ℝ f (t, q) (1, c) := by simpa using htotal.deriv
    _ = fderiv ℝ f (t, q) (1, 0) + fderiv ℝ f (t, q) (0, c) := by
          rw [show ((1 : ℝ), c) = (1, 0) + (0, c) by ext <;> simp, map_add]
    _ = deriv (fun s => f (s, q)) t +
        inner ℝ c (gradient (fun y => f (t, y)) q) := by
          rw [← htime', ← hgrad]

private theorem krLemRepSmoothing_transportLine_hasDerivAt {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (z : ℝ × GKEK.Phase d) :
    HasDerivAt (fun r : ℝ => φ (z.1 + r,
      GKEK.Phase.mk (z.2.q + r • z.2.p) z.2.p))
      (GKEK.kineticTransport φ z) 0 := by
  let F : ℝ × GKEK.Pos d → ℝ := fun x => φ (x.1, GKEK.Phase.mk x.2 z.2.p)
  have hphaseMap : ContDiff ℝ 1
      (fun x : ℝ × GKEK.Pos d => GKEK.Phase.mk x.2 z.2.p) := by
    have hmk : ContDiff ℝ 1
        (fun pq : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk pq.1 pq.2) :=
      krLemRepSmoothing_phaseMk_contDiff.of_le (by norm_num)
    have hpair : ContDiff ℝ 1
        (fun x : ℝ × GKEK.Pos d => (x.2, z.2.p)) :=
      contDiff_snd.prodMk contDiff_const
    change ContDiff ℝ 1 (fun x : ℝ × GKEK.Pos d =>
      GKEK.Phase.mk ((fun y => (y.2, z.2.p)) x).1
        ((fun y => (y.2, z.2.p)) x).2)
    exact hmk.comp hpair
  have hmap : DifferentiableAt ℝ
      (fun x : ℝ × GKEK.Pos d => (x.1, GKEK.Phase.mk x.2 z.2.p))
      (z.1, z.2.q) := by
    exact (contDiff_fst.prodMk hphaseMap).differentiable (by norm_num) _
  have hF : DifferentiableAt ℝ F (z.1, z.2.q) :=
    (hφ.differentiable (by norm_num) (z.1, GKEK.Phase.mk z.2.q z.2.p)).comp
      (z.1, z.2.q) hmap
  have hderiv := krLemRepSmoothing_derivShear F z.1 z.2.q z.2.p hF
  have hline : HasDerivAt (fun s : ℝ => F (s, z.2.q + (s - z.1) • z.2.p))
      (GKEK.kineticTransport φ z) z.1 := by
    have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective 2
      rfl
    have htarget : deriv (fun s : ℝ => F (s, z.2.q + (s - z.1) • z.2.p)) z.1 =
        GKEK.kineticTransport φ z := by
      simpa [F, GKEK.kineticTransport, GKEK.dT, GKEK.gradQ, hphase] using hderiv
    have hpoint : (z.1, z.2.q + (z.1 - z.1) • z.2.p) = (z.1, z.2.q) := by simp
    have hcurve : DifferentiableAt ℝ
        (fun s : ℝ => (s, z.2.q + (s - z.1) • z.2.p)) z.1 := by fun_prop
    have hFcurve : DifferentiableAt ℝ F
        (z.1, z.2.q + (z.1 - z.1) • z.2.p) := by
      simpa [hpoint] using hF
    have hdifferentiable := hFcurve.comp z.1 hcurve
    convert hdifferentiable.hasDerivAt using 1
    · funext s
      rfl
    · exact htarget.symm
  have hshift := hline.comp_of_eq 0 (hasDerivAt_id 0 |>.const_add z.1) (by simp)
  have hshift' : HasDerivAt ((fun s : ℝ => F (s, z.2.q + (s - z.1) • z.2.p)) ∘
      fun r => z.1 + r) (GKEK.kineticTransport φ z) 0 := by
    simpa using hshift
  apply hshift'.congr_of_eventuallyEq
  filter_upwards with r
  simp [F, add_comm, sub_eq_add_neg]

private def krLemRepSmoothing_kernel {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (z w : ℝ × GKEK.Phase d) : ℝ :=
  ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))

private def krLemRepSmoothing_transportPoint {d : ℕ}
    (z : ℝ × GKEK.Phase d) (r : ℝ) : ℝ × GKEK.Phase d :=
  (z.1 + r, GKEK.Phase.mk (z.2.q + r • z.2.p) z.2.p)

private theorem krLemRepSmoothing_transportPoint_eq_add {d : ℕ}
    (z : ℝ × GKEK.Phase d) (r : ℝ) :
    krLemRepSmoothing_transportPoint z r =
      z + r • (1, GKEK.Phase.mk z.2.p 0) := by
  ext
  · simp [krLemRepSmoothing_transportPoint]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext <;>
      simp [krLemRepSmoothing_transportPoint, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem krLemRepSmoothing_inverse_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) := by
  rcases groupJacobians (0, GKEK.Phase.mk 0 0) with
    ⟨_, _, _, _, _, hinvCD, _⟩
  exact hinvCD

private theorem krLemRepSmoothing_kernel_joint_contDiff {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (Function.uncurry (krLemRepSmoothing_kernel ρ)) := by
  exact hρ.comp krLemRepSmoothing_groupMulInv_contDiff

private theorem krLemRepSmoothing_kernel_hasCompactSupport {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (z : ℝ × GKEK.Phase d) :
    HasCompactSupport (krLemRepSmoothing_kernel ρ z) := by
  let T : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    fun a => GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  have hT : Continuous T := by
    exact (krLemRepSmoothing_groupMul_contDiff.continuous.comp
      (krLemRepSmoothing_inverse_contDiff.continuous.prodMk continuous_const))
  have hK : IsCompact (T '' tsupport ρ) := hρc.image hT
  have hrecover (w : ℝ × GKEK.Phase d) :
      T (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) = w := by
    dsimp [T]
    ext
    · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
      apply Prod.ext <;> module
  have hsupport : Function.support (krLemRepSmoothing_kernel ρ z) ⊆ T '' tsupport ρ := by
    intro w hw
    have hρne : ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ≠ 0 := by
      intro hzero
      exact (Function.mem_support.mp hw) (by simp [krLemRepSmoothing_kernel, hzero])
    have hu : GKEK.kolmogorovMul z (GKEK.kolmogorovInv w) ∈ tsupport ρ :=
      subset_closure (Function.mem_support.mpr hρne)
    refine ⟨GKEK.kolmogorovMul z (GKEK.kolmogorovInv w), hu, ?_⟩
    exact hrecover w
  exact HasCompactSupport.of_support_subset_isCompact hK hsupport

private theorem krLemRepSmoothing_transportKernelArg {d : ℕ}
    (z w : ℝ × GKEK.Phase d) (r : ℝ) :
    GKEK.kolmogorovMul (krLemRepSmoothing_transportPoint z r)
        (GKEK.kolmogorovInv w) =
      GKEK.kolmogorovMul z
        (GKEK.kolmogorovInv (krLemRepSmoothing_transportPoint w (-r))) := by
  ext
  · simp [krLemRepSmoothing_transportPoint, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, add_comm, add_left_comm, add_assoc]
  · apply WithLp.ofLp_injective 2
    simp only [krLemRepSmoothing_transportPoint, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.ofLp_toLp]
    apply Prod.ext <;> module

private theorem krLemRepSmoothing_momentumKernelArg {d : ℕ}
    (z w : ℝ × GKEK.Phase d) (v : GKEK.Pos d) :
    GKEK.kolmogorovMul z (GKEK.kolmogorovInv (w.1, GKEK.Phase.mk w.2.q v)) =
      GKEK.kolmogorovMul
        (z.1, GKEK.Phase.mk z.2.q (z.2.p + w.2.p - v))
        (GKEK.kolmogorovInv w) := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext <;> module

private theorem krLemRepSmoothing_kernel_leftSlice_contDiff {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (w : ℝ × GKEK.Phase d) :
    ContDiff ℝ 1 (fun a => krLemRepSmoothing_kernel ρ a w) := by
  have hjoint : ContDiff ℝ 1
      (Function.uncurry (krLemRepSmoothing_kernel ρ)) :=
    (krLemRepSmoothing_kernel_joint_contDiff ρ hρ).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hmap : ContDiff ℝ 1 (fun a : ℝ × GKEK.Phase d => (a, w)) := by fun_prop
  change ContDiff ℝ 1
    ((Function.uncurry (krLemRepSmoothing_kernel ρ)) ∘ fun a => (a, w))
  exact hjoint.comp hmap

private theorem krLemRepSmoothing_kernel_rightSlice_contDiff {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z : ℝ × GKEK.Phase d) :
    ContDiff ℝ 1 (fun b => krLemRepSmoothing_kernel ρ z b) := by
  have hjoint : ContDiff ℝ 1
      (Function.uncurry (krLemRepSmoothing_kernel ρ)) :=
    (krLemRepSmoothing_kernel_joint_contDiff ρ hρ).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hmap : ContDiff ℝ 1 (fun b : ℝ × GKEK.Phase d => (z, b)) := by fun_prop
  change ContDiff ℝ 1
    ((Function.uncurry (krLemRepSmoothing_kernel ρ)) ∘ fun b => (z, b))
  exact hjoint.comp hmap

private theorem krLemRepSmoothing_kernel_transport_identity {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z w : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun a => krLemRepSmoothing_kernel ρ a w) z =
      -GKEK.kineticTransport (fun b => krLemRepSmoothing_kernel ρ z b) w := by
  let left := fun r : ℝ =>
    krLemRepSmoothing_kernel ρ (krLemRepSmoothing_transportPoint z r) w
  let right := fun r : ℝ =>
    krLemRepSmoothing_kernel ρ z (krLemRepSmoothing_transportPoint w r)
  have hleft := krLemRepSmoothing_transportLine_hasDerivAt
    (fun a => krLemRepSmoothing_kernel ρ a w)
    (krLemRepSmoothing_kernel_leftSlice_contDiff ρ hρ w) z
  have hright := krLemRepSmoothing_transportLine_hasDerivAt
    (fun b => krLemRepSmoothing_kernel ρ z b)
    (krLemRepSmoothing_kernel_rightSlice_contDiff ρ hρ z) w
  have hpath : left = fun r => right (-r) := by
    funext r
    change ρ (GKEK.kolmogorovMul (krLemRepSmoothing_transportPoint z r)
        (GKEK.kolmogorovInv w)) =
      ρ (GKEK.kolmogorovMul z
        (GKEK.kolmogorovInv (krLemRepSmoothing_transportPoint w (-r))))
    rw [krLemRepSmoothing_transportKernelArg]
  have hneg := hright.comp_of_eq 0 (hasDerivAt_neg 0) (by simp)
  calc
    GKEK.kineticTransport (fun a => krLemRepSmoothing_kernel ρ a w) z =
        deriv left 0 := hleft.deriv.symm
    _ = deriv (fun r => right (-r)) 0 := by rw [hpath]
    _ = GKEK.kineticTransport (fun b => krLemRepSmoothing_kernel ρ z b) w * (-1) := by
        exact hneg.deriv
    _ = _ := by ring

private theorem krLemRepSmoothing_kernel_momentumSlice_relation {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (z w : ℝ × GKEK.Phase d) :
    (fun v => krLemRepSmoothing_kernel ρ z (w.1, GKEK.Phase.mk w.2.q v)) =
      (fun v => krLemRepSmoothing_kernel ρ
        (z.1, GKEK.Phase.mk z.2.q (z.2.p + w.2.p - v)) w) := by
  funext v
  change ρ (GKEK.kolmogorovMul z
      (GKEK.kolmogorovInv (w.1, GKEK.Phase.mk w.2.q v))) =
    ρ (GKEK.kolmogorovMul
      (z.1, GKEK.Phase.mk z.2.q (z.2.p + w.2.p - v))
      (GKEK.kolmogorovInv w))
  rw [krLemRepSmoothing_momentumKernelArg]

private theorem krLemRepSmoothing_kernel_gradP_identity {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z w : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun a => krLemRepSmoothing_kernel ρ a w) z =
      -GKEK.gradP (fun b => krLemRepSmoothing_kernel ρ z b) w := by
  let A : GKEK.Pos d → ℝ := fun p =>
    krLemRepSmoothing_kernel ρ (z.1, GKEK.Phase.mk z.2.q p) w
  let B : GKEK.Pos d → ℝ := fun v =>
    krLemRepSmoothing_kernel ρ z (w.1, GKEK.Phase.mk w.2.q v)
  let c := z.2.p + w.2.p
  have hA : ContDiff ℝ 1 A := by
    have hjoint : ContDiff ℝ 1
        (Function.uncurry (krLemRepSmoothing_kernel ρ)) :=
      (krLemRepSmoothing_kernel_joint_contDiff ρ hρ).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hphase : ContDiff ℝ 1 (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      have hpair : ContDiff ℝ 1 (fun p : GKEK.Pos d => (z.2.q, p)) :=
        contDiff_const.prodMk contDiff_id
      have hmk : ContDiff ℝ 1
          (fun qp : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk qp.1 qp.2) :=
        krLemRepSmoothing_phaseMk_contDiff.of_le (by norm_num)
      simpa only [Function.comp_def] using hmk.comp hpair
    have hmap : ContDiff ℝ 1 (fun p : GKEK.Pos d =>
        ((z.1, GKEK.Phase.mk z.2.q p), w)) :=
      (contDiff_const.prodMk hphase).prodMk contDiff_const
    change ContDiff ℝ 1
      ((Function.uncurry (krLemRepSmoothing_kernel ρ)) ∘
        fun p => ((z.1, GKEK.Phase.mk z.2.q p), w))
    exact hjoint.comp hmap
  have hslice := krLemRepSmoothing_kernel_momentumSlice_relation ρ z w
  have hB : B = fun v => A (c - v) := by
    funext v
    have hv : z.2.p + w.2.p - v = c - v := rfl
    simpa [A, B, c, hv] using congrFun hslice v
  have hreflect := krLemRepSmoothing_gradient_reflection A hA c w.2.p
  have hpoint : c - w.2.p = z.2.p := by dsimp [c]; module
  have hreflect' : gradient (fun v => A (c - v)) w.2.p = -gradient A z.2.p := by
    simpa [hpoint] using hreflect
  change gradient A z.2.p = -gradient B w.2.p
  rw [hB]
  rw [hreflect']
  simp

private theorem krLemRepSmoothing_kernel_lapP_identity {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z w : ℝ × GKEK.Phase d) :
    GKEK.lapP (fun a => krLemRepSmoothing_kernel ρ a w) z =
      GKEK.lapP (fun b => krLemRepSmoothing_kernel ρ z b) w := by
  let A : GKEK.Pos d → ℝ := fun p =>
    krLemRepSmoothing_kernel ρ (z.1, GKEK.Phase.mk z.2.q p) w
  let B : GKEK.Pos d → ℝ := fun v =>
    krLemRepSmoothing_kernel ρ z (w.1, GKEK.Phase.mk w.2.q v)
  let c := z.2.p + w.2.p
  have hA : ContDiff ℝ 2 A := by
    have hjoint : ContDiff ℝ 2
        (Function.uncurry (krLemRepSmoothing_kernel ρ)) :=
      (krLemRepSmoothing_kernel_joint_contDiff ρ hρ).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hphase : ContDiff ℝ 2 (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      have hpair : ContDiff ℝ 2 (fun p : GKEK.Pos d => (z.2.q, p)) :=
        contDiff_const.prodMk contDiff_id
      have hmk : ContDiff ℝ 2
          (fun qp : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk qp.1 qp.2) :=
        krLemRepSmoothing_phaseMk_contDiff.of_le (by norm_num)
      simpa only [Function.comp_def] using hmk.comp hpair
    have hmap : ContDiff ℝ 2 (fun p : GKEK.Pos d =>
        ((z.1, GKEK.Phase.mk z.2.q p), w)) :=
      (contDiff_const.prodMk hphase).prodMk contDiff_const
    change ContDiff ℝ 2
      ((Function.uncurry (krLemRepSmoothing_kernel ρ)) ∘
        fun p => ((z.1, GKEK.Phase.mk z.2.q p), w))
    exact hjoint.comp hmap
  have hslice := krLemRepSmoothing_kernel_momentumSlice_relation ρ z w
  have hB : B = fun v => A (c - v) := by
    funext v
    have hv : z.2.p + w.2.p - v = c - v := rfl
    simpa [A, B, c, hv] using congrFun hslice v
  have hreflect := krLemRepSmoothing_laplacian_reflection A hA c w.2.p
  have hpoint : c - w.2.p = z.2.p := by dsimp [c]; module
  change Δ A z.2.p = Δ B w.2.p
  rw [hB]
  simpa [hpoint] using hreflect.symm

private theorem krLemRepSmoothing_smoothedTransport {d : ℕ}
    (f ρ : ℝ × GKEK.Phase d → ℝ) (hf : Integrable f)
    (hfc : HasCompactSupport f) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport
        (fun x => ∫ a, f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) x) * ρ a ∂volume) z =
      ∫ w, f w * fderiv ℝ (fun x => krLemRepSmoothing_kernel ρ x w) z
        (1, GKEK.Phase.mk z.2.p 0) ∂volume := by
  let K : Set (ℝ × GKEK.Phase d) := tsupport f
  let k := krLemRepSmoothing_kernel ρ
  have hK : IsCompact K := hfc
  have hfK : IntegrableOn f K volume := hf.integrableOn
  have hk : ContDiff ℝ 2 (Function.uncurry k) := by
    exact (krLemRepSmoothing_kernel_joint_contDiff ρ hρ).of_le (by norm_num)
  let conv : ℝ × GKEK.Phase d → ℝ := fun x =>
    ∫ a, f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) x) * ρ a ∂volume
  have hpath (r : ℝ) :
      krLemRepSmoothing_transportPoint z r =
        z + r • (1, GKEK.Phase.mk z.2.p 0) :=
    krLemRepSmoothing_transportPoint_eq_add z r
  have hEq : (fun r : ℝ => ∫ w in K, f w * k (z + r •
        (1, GKEK.Phase.mk z.2.p 0)) w ∂volume) =
      fun r => conv (krLemRepSmoothing_transportPoint z r) := by
    funext r
    rw [hpath]
    change (∫ w in K, f w * ρ
        (GKEK.kolmogorovMul (z + r • (1, GKEK.Phase.mk z.2.p 0))
          (GKEK.kolmogorovInv w)) ∂volume) = _
    rw [← krLemRepSmoothing_integral_eq_setIntegral_of_supported f hfc]
    simpa [conv, k, krLemRepSmoothing_kernel, hpath] using
      (krLemRepSmoothing_changeVariables f ρ
        (krLemRepSmoothing_transportPoint z r)).symm
  have hline := krLemRepSmoothing_weightedLineIntegral_hasDerivAt
    hK f hfK k hk z (1, GKEK.Phase.mk z.2.p 0)
  have hI : HasDerivAt (fun r : ℝ => conv (krLemRepSmoothing_transportPoint z r))
      (∫ w in K, f w * fderiv ℝ (fun x => k x w) z
        (1, GKEK.Phase.mk z.2.p 0) ∂volume) 0 := by
    apply hline.congr_of_eventuallyEq
    filter_upwards with r
    exact (congrFun hEq r).symm
  have hconvSmooth := krLemRepSmoothing_scalarConvolution_contDiff
    f ρ hf hfc hρ hρc
  have hconvLine := krLemRepSmoothing_transportLine_hasDerivAt conv
    (hconvSmooth.of_le (by norm_num)) z
  have hconvLine' : HasDerivAt
      (fun r : ℝ => conv (krLemRepSmoothing_transportPoint z r))
      (GKEK.kineticTransport conv z) 0 := by
    simpa [krLemRepSmoothing_transportPoint] using hconvLine
  have hval := hI.unique hconvLine'
  rw [← krLemRepSmoothing_integral_eq_setIntegral_of_supported f hfc] at hval
  exact hval.symm

private theorem krLemRepSmoothing_momentumPoint_eq_add {d : ℕ}
    (z : ℝ × GKEK.Phase d) (e : GKEK.Pos d) (r : ℝ) :
    (z.1, GKEK.Phase.mk z.2.q (z.2.p + r • e)) =
      z + r • (0, GKEK.Phase.mk 0 e) := by
  apply Prod.ext
  · simp
  · apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem krLemRepSmoothing_deriv_deriv_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x v : E) :
    deriv (fun t => deriv (fun s : ℝ => f (x + s • v)) t) 0 =
      fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hcurve (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add x
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • v))
      (fderiv ℝ f (x + t • v) v) t := by
    have hfd := (hf.differentiable (by norm_num) (x + t • v)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt t (hcurve t)
    simpa [Function.comp_def] using hcomp
  have hderiv : (fun t => deriv (fun s : ℝ => f (x + s • v)) t) =
      fun t => fderiv ℝ f (x + t • v) v := by
    funext t
    exact (hline t).deriv
  let g : E → ℝ := fun y => fderiv ℝ f y v
  have hg : DifferentiableAt ℝ g x := by
    have hfg : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      hf.contDiffAt (x := x) |>.fderiv_right (m := 1) (by norm_num)
    exact (hfg.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hx : x + (0 : ℝ) • v = x := by simp
  have hcurve0 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := hcurve 0
  have hg0 : DifferentiableAt ℝ g (x + (0 : ℝ) • v) := by simpa [hx] using hg
  have hcomp := hg0.hasFDerivAt.comp_hasDerivAt 0 hcurve0
  calc
    _ = deriv (fun t : ℝ => g (x + t • v)) 0 := by rw [hderiv]
    _ = fderiv ℝ g x v := by
      simpa [g, hx, Function.comp_def] using hcomp.deriv

private theorem krLemRepSmoothing_directionalSecond_eq_iterated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hfdDiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    hfd.differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply hfdDiff (differentiableAt_const v)]
  simp

private theorem krLemRepSmoothing_lapP_eq_sum_lineSecond
    {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (z : ℝ × GKEK.Phase d) :
    GKEK.lapP f z = ∑ i : Fin d,
      deriv (fun t => deriv (fun s : ℝ => f
        (z.1, GKEK.Phase.mk z.2.q (z.2.p + s • EuclideanSpace.single i 1))) t) 0 := by
  let g : GKEK.Pos d → ℝ := fun p => f (z.1, GKEK.Phase.mk z.2.q p)
  have hg : ContDiff ℝ 2 g := by
    have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk z.2.q p)) := by
      have hmk := krLemRepSmoothing_phaseMk_contDiff (d := d)
      have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
          GKEK.Phase.mk z.2.q p) := by
        have hp : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) :=
          contDiff_const.prodMk contDiff_id
        exact hmk.comp hp
      exact contDiff_const.prodMk hphase
    exact (hf.comp hmap).of_le (by norm_num)
  let b : OrthonormalBasis (Fin d) ℝ (GKEK.Pos d) := EuclideanSpace.basisFun (Fin d) ℝ
  have hb (i : Fin d) : b i = EuclideanSpace.single i 1 := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hDir (i : Fin d) :
      fderiv ℝ (fun p => fderiv ℝ g p (EuclideanSpace.single i 1)) z.2.p
        (EuclideanSpace.single i 1) =
      deriv (fun t => deriv (fun s : ℝ => g
        (z.2.p + s • EuclideanSpace.single i 1)) t) 0 := by
    symm
    exact krLemRepSmoothing_deriv_deriv_line g hg z.2.p (EuclideanSpace.single i 1)
  have hlap : Δ g z.2.p = ∑ i : Fin d,
      fderiv ℝ (fun p => fderiv ℝ g p (EuclideanSpace.single i 1)) z.2.p
        (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    change (∑ i : Fin d, iteratedFDeriv ℝ 2 g z.2.p ![b i, b i]) = _
    apply Finset.sum_congr rfl
    intro i hi
    rw [hb i]
    exact (krLemRepSmoothing_directionalSecond_eq_iterated g z.2.p
      (EuclideanSpace.single i 1) hg.contDiffAt).symm
  change Δ g z.2.p = _
  rw [hlap]
  apply Finset.sum_congr rfl
  intro i hi
  exact hDir i

private theorem krLemRepSmoothing_kernel_secondDirectional_contDiff {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (v : ℝ × GKEK.Phase d) :
    ContDiff ℝ 1 (Function.uncurry (fun x w =>
      fderiv ℝ (fun y => fderiv ℝ (fun u =>
        krLemRepSmoothing_kernel ρ u w) y v) x v)) := by
  let k := krLemRepSmoothing_kernel ρ
  have hk3 : ContDiff ℝ 3 (Function.uncurry k) :=
    (krLemRepSmoothing_kernel_joint_contDiff ρ hρ).of_le (by norm_num)
  have hk3On : ContDiffOn ℝ 3 (Function.uncurry k) (Set.univ ×ˢ Set.univ) := by
    simpa using hk3.contDiffOn
  have hkDerivOn : ContDiffOn ℝ 2
      (fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        fderiv ℝ (fun x => k x xw.2) xw.1) (Set.univ ×ˢ Set.univ) :=
    hk3On.fderiv_left isOpen_univ
  let L : ((ℝ × GKEK.Phase d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ v
  let k₁ : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ :=
    fun x w => fderiv ℝ (fun y => k y w) x v
  have hfirstOn : ContDiffOn ℝ 2
      (Function.uncurry k₁)
      (Set.univ ×ˢ Set.univ) := by
    have hcomp := hkDerivOn.continuousLinearMap_comp L
    have hfun : Function.uncurry k₁ =
        L ∘ fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          fderiv ℝ (fun x => k x xw.2) xw.1 := by
      funext xw
      rfl
    rw [hfun]
    exact hcomp
  have hpartial : ContDiffOn ℝ 1
      (fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        fderiv ℝ (fun y => k₁ y xw.2) xw.1)
      (Set.univ ×ˢ Set.univ) := by
    exact hfirstOn.fderiv_left isOpen_univ
  let L₂ : ((ℝ × GKEK.Phase d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ v
  have hsecondDerivOn : ContDiffOn ℝ 1
      (fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        fderiv ℝ (fun y => k₁ y xw.2) xw.1 v)
      (Set.univ ×ˢ Set.univ) := by
    have hcomp := hpartial.continuousLinearMap_comp L₂
    have hfun : (fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        fderiv ℝ (fun y => k₁ y xw.2) xw.1 v) =
        L₂ ∘ fun xw : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          fderiv ℝ (fun y => k₁ y xw.2) xw.1 := by
      funext xw
      rfl
    rw [hfun]
    exact hcomp
  have hsecondOn : ContDiffOn ℝ 1
      (Function.uncurry (fun x w =>
        fderiv ℝ (fun y => fderiv ℝ (fun u => k u w) y v) x v)) Set.univ := by
    change ContDiffOn ℝ 1 (fun xw : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) =>
      fderiv ℝ (fun y => fderiv ℝ (fun u => k u xw.2) y v) xw.1 v) Set.univ
    simpa [k₁, k] using hsecondDerivOn
  exact contDiffOn_univ.mp hsecondOn

private theorem krLemRepSmoothing_integrable_finset_sum {α ι : Type*}
    [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x => ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (g i) μ := fun i hi => hg i (by simp [hi])
    have hhead := hg a (by simp [ha])
    convert hhead.add (ih htail) using 1
    ext x
    simp [Finset.sum_insert, ha]

private theorem krLemRepSmoothing_integral_finset_sum {α ι : Type*}
    [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (g i) μ := fun i hi => hg i (by simp [hi])
    have hhead := hg a (by simp [ha])
    calc
      ∫ x, (∑ i ∈ insert a s, g i x) ∂μ =
          ∫ x, (g a x + ∑ i ∈ s, g i x) ∂μ := by
            congr 1
            ext x
            simp [Finset.sum_insert, ha]
      _ = ∫ x, g a x ∂μ + ∫ x, (∑ i ∈ s, g i x) ∂μ := by
            exact integral_add hhead (krLemRepSmoothing_integrable_finset_sum s g htail)
      _ = ∫ x, g a x ∂μ + ∑ i ∈ s, ∫ x, g i x ∂μ := by rw [ih htail]
      _ = ∑ i ∈ insert a s, ∫ x, g i x ∂μ := by simp [Finset.sum_insert, ha]

private theorem krLemRepSmoothing_smoothedLapP {d : ℕ}
    (f ρ : ℝ × GKEK.Phase d → ℝ) (hf : Integrable f)
    (hfc : HasCompactSupport f) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (z : ℝ × GKEK.Phase d) :
    GKEK.lapP (fun x => ∫ a,
      f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) x) * ρ a ∂volume) z =
      ∫ w, f w * GKEK.lapP (fun x => krLemRepSmoothing_kernel ρ x w) z ∂volume := by
  classical
  let K : Set (ℝ × GKEK.Phase d) := tsupport f
  let k := krLemRepSmoothing_kernel ρ
  let conv : ℝ × GKEK.Phase d → ℝ := fun x =>
    ∫ a, f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) x) * ρ a ∂volume
  have hK : IsCompact K := hfc
  have hfK : IntegrableOn f K volume := hf.integrableOn
  have hk : ContDiff ℝ ∞ (Function.uncurry k) :=
    krLemRepSmoothing_kernel_joint_contDiff ρ hρ
  have hconvSmooth : ContDiff ℝ ∞ conv :=
    krLemRepSmoothing_scalarConvolution_contDiff f ρ hf hfc hρ hρc
  have hLapFormula := krLemRepSmoothing_lapP_eq_sum_lineSecond conv hconvSmooth z
  let e (i : Fin d) : GKEK.Pos d := EuclideanSpace.single i 1
  let v (i : Fin d) : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 (e i))
  let M (i : Fin d) (w : ℝ × GKEK.Phase d) : ℝ :=
    fderiv ℝ (fun x => fderiv ℝ (fun y => k y w) (x) (v i)) z (v i)
  let D (i : Fin d) (w : ℝ × GKEK.Phase d) : ℝ :=
    deriv (fun t => deriv (fun s : ℝ =>
      k (z.1, GKEK.Phase.mk z.2.q (z.2.p + s • e i)) w) t) 0
  have hMcont (i : Fin d) : Continuous (M i) := by
    have hjoint := krLemRepSmoothing_kernel_secondDirectional_contDiff ρ hρ (v i)
    have hmap : Continuous (fun w : ℝ × GKEK.Phase d => (z, w)) := by fun_prop
    change Continuous ((Function.uncurry (fun x w => M i w)) ∘ fun w => (z, w))
    exact hjoint.continuous.comp hmap
  have hMD (i : Fin d) (w : ℝ × GKEK.Phase d) : M i w = D i w := by
    let g : (ℝ × GKEK.Phase d) → ℝ := fun x => k x w
    have hg : ContDiff ℝ 2 g := by
      have hmap : ContDiff ℝ ∞ (fun x : ℝ × GKEK.Phase d => (x, w)) := by fun_prop
      exact (hk.comp hmap).of_le (by norm_num)
    have hline := krLemRepSmoothing_deriv_deriv_line g hg z (v i)
    have hpath : (fun s : ℝ => g (z + s • v i)) = fun s =>
        k (z.1, GKEK.Phase.mk z.2.q (z.2.p + s • e i)) w := by
      funext s
      rw [← krLemRepSmoothing_momentumPoint_eq_add z (e i) s]
    have hlineEq := congrArg (fun q : ℝ → ℝ => deriv (fun t => deriv q t) 0) hpath
    dsimp [M, D, g, v]
    rw [← hlineEq]
    exact hline.symm
  have hmint (i : Fin d) : IntegrableOn (fun w => f w * M i w) K volume := by
    obtain ⟨C, hC⟩ := hK.bddAbove_image (hMcont i).norm.continuousOn
    let C' := max C 0
    have hbound : ∀ w ∈ K, ‖M i w‖ ≤ C' := by
      intro w hw
      exact (hC ⟨w, hw, rfl⟩).trans (le_max_left ..)
    apply hfK.mul_bdd (hMcont i).aestronglyMeasurable (c := C')
    filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
    exact hbound w hw
  have hKernelLap (w : ℝ × GKEK.Phase d) :
      GKEK.lapP (fun x => k x w) z = ∑ i : Fin d, M i w := by
    have hmap : ContDiff ℝ ∞
        (fun x : ℝ × GKEK.Phase d => (x, w)) := contDiff_id.prodMk contDiff_const
    have hkSlice : ContDiff ℝ ∞ (fun x => k x w) := by
      have hfun : (Function.uncurry k ∘ fun x : ℝ × GKEK.Phase d => (x, w)) =
          fun x => k x w := by
        funext x
        rfl
      rw [← hfun]
      exact hk.comp hmap
    rw [krLemRepSmoothing_lapP_eq_sum_lineSecond (fun x => k x w)
      hkSlice z]
    apply Finset.sum_congr rfl
    intro i hi
    exact (hMD i w).symm
  have hSetIntegral :
      ∫ w in K, f w * GKEK.lapP (fun x => k x w) z ∂volume =
        ∑ i : Fin d, ∫ w in K, f w * M i w ∂volume := by
    have hpoint (w : ℝ × GKEK.Phase d) :
        f w * GKEK.lapP (fun x => k x w) z = ∑ i : Fin d, f w * M i w := by
      rw [hKernelLap w, Finset.mul_sum]
    rw [← integral_indicator hK.measurableSet]
    have hsumInt : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun w => Set.indicator K (fun w => f w * M i w) w) volume := by
      intro i hi
      obtain ⟨C, hC⟩ := hK.bddAbove_image (hMcont i).norm.continuousOn
      let C' := max C 0
      have hbound : ∀ w ∈ K, ‖M i w‖ ≤ C' := by
        intro w hw
        exact (hC ⟨w, hw, rfl⟩).trans (le_max_left ..)
      have hI : IntegrableOn (fun w => f w * M i w) K volume := by
        apply hfK.mul_bdd (hMcont i).aestronglyMeasurable (c := C')
        filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
        exact hbound w hw
      exact hI.integrable_indicator hK.measurableSet
    calc
      ∫ w, (Set.indicator K (fun w => f w * GKEK.lapP (fun x => k x w) z)) w ∂volume =
          ∫ w, ∑ i : Fin d, Set.indicator K (fun w => f w * M i w) w ∂volume := by
            apply integral_congr_ae
            filter_upwards with w
            by_cases hw : w ∈ K <;> simp [hw, hpoint w]
      _ = ∑ i : Fin d, ∫ w, Set.indicator K (fun w => f w * M i w) w ∂volume := by
            simpa using krLemRepSmoothing_integral_finset_sum
              (Finset.univ : Finset (Fin d))
              (fun i w => Set.indicator K (fun w => f w * M i w) w) hsumInt
      _ = ∑ i : Fin d, ∫ w in K, f w * M i w ∂volume := by
            simp_rw [integral_indicator hK.measurableSet]
  have hSetLine (i : Fin d) :
      deriv (fun t => deriv (fun s : ℝ => conv
        (z.1, GKEK.Phase.mk z.2.q (z.2.p + s • e i))) t) 0 =
        ∫ w in K, f w * M i w ∂volume := by
    let I : ℝ → ℝ := fun t => ∫ w in K, f w * k (z + t • v i) w ∂volume
    let J : ℝ → ℝ := fun t => conv (z.1,
      GKEK.Phase.mk z.2.q (z.2.p + t • e i))
    have hEq : I = J := by
      funext t
      dsimp [I, J, conv]
      rw [← krLemRepSmoothing_momentumPoint_eq_add z (e i) t]
      change (∫ w in K, f w * ρ
          (GKEK.kolmogorovMul (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e i))
            (GKEK.kolmogorovInv w)) ∂volume) = _
      rw [← krLemRepSmoothing_integral_eq_setIntegral_of_supported f hfc]
      exact (krLemRepSmoothing_changeVariables f ρ
        (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e i))).symm
    have hSecond := krLemRepSmoothing_weightedLineIntegral_hasSecondDerivAt
      hK f hfK k hk z (v i)
    have hEq₂ := congrArg (fun q : ℝ → ℝ => deriv (fun t => deriv q t) 0) hEq
    have hMpoint (w : ℝ × GKEK.Phase d) :
        fderiv ℝ (fun x => fderiv ℝ (fun y => k y w) x (v i)) z (v i) = M i w := by
      rfl
    calc
      _ = deriv (fun t => deriv I t) 0 := by
        simpa [J] using hEq₂.symm
      _ = ∫ w in K, f w * fderiv ℝ
          (fun x => fderiv ℝ (fun y => k y w) x (v i)) z (v i) ∂volume := hSecond.deriv
      _ = _ := by simp [hMpoint]
  have hSetLineSum :
      GKEK.lapP conv z = ∑ i : Fin d, ∫ w in K, f w * M i w ∂volume := by
    rw [hLapFormula]
    apply Finset.sum_congr rfl
    intro i hi
    exact hSetLine i
  have hSupported := krLemRepSmoothing_integral_eq_setIntegral_of_supported f hfc
    (fun w => GKEK.lapP (fun x => k x w) z)
  have hFinal : GKEK.lapP conv z =
      ∫ w, f w * GKEK.lapP (fun x => k x w) z ∂volume := by
    exact hSetLineSum.trans (hSetIntegral.symm.trans hSupported.symm)
  simpa [conv, k, krLemRepSmoothing_kernel] using hFinal

private theorem krLemRepSmoothing_kernel_transport_derivative {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z w : ℝ × GKEK.Phase d) :
    fderiv ℝ (fun x => krLemRepSmoothing_kernel ρ x w) z
        (1, GKEK.Phase.mk z.2.p 0) =
      GKEK.kineticTransport (fun x => krLemRepSmoothing_kernel ρ x w) z := by
  let k := krLemRepSmoothing_kernel ρ
  let v : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk z.2.p 0)
  have hk : ContDiff ℝ 1 (fun x => k x w) :=
    krLemRepSmoothing_kernel_leftSlice_contDiff ρ hρ w
  have hfd := (hk.differentiable (by norm_num) z).hasFDerivAt
  have hcurve : HasDerivAt (fun r : ℝ => z + r • v) v (0 : ℝ) := by
    simpa [add_comm] using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
  have hfd0 : HasFDerivAt (fun x => k x w)
      (fderiv ℝ (fun x => k x w) z) (z + (0 : ℝ) • v) := by
    simpa using hfd
  have hchain := hfd0.comp_hasDerivAt 0 hcurve
  have hline := krLemRepSmoothing_transportLine_hasDerivAt
    (fun x => k x w) hk z
  have hline' : HasDerivAt (fun r : ℝ => k (z + r • v) w)
      (GKEK.kineticTransport (fun x => k x w) z) 0 := by
    apply hline.congr_of_eventuallyEq
    filter_upwards with r
    have hpath : z + r • v = krLemRepSmoothing_transportPoint z r := by
      simpa [v] using (krLemRepSmoothing_transportPoint_eq_add z r).symm
    exact congrArg (fun y => k y w) hpath
  have hchain' : HasDerivAt (fun r : ℝ => k (z + r • v) w)
      (fderiv ℝ (fun x => k x w) z v) 0 := by
    simpa [Function.comp_def] using hchain
  have hderiv := hchain'.unique hline'
  simpa [v, k] using hderiv

private theorem krLemRepSmoothing_smoothedEquation
    {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ)
    (m : Measure (ℝ × GKEK.Phase d))
    (hf : Integrable f) (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (_hcF₂ : HasCompactSupport F₂) [IsFiniteMeasure m]
    (heq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      ∫ z, f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
          ∫ z, F₂ z * φ z ∂volume - ∫ z, φ z ∂m)
    (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρsmooth : ContDiff ℝ ∞ ρ) (hρcompact : HasCompactSupport ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      Real.rpow δ (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
    let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', f (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
    let F₁δ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      ∫ z', ρδ z' • F₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
    let F₂δ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', F₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
    let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m
    let divF₁δ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∑ i : Fin d,
        fderiv ℝ (fun p : GKEK.Pos d => F₁δ (z.1, GKEK.Phase.mk z.2.q p) i)
          z.2.p (EuclideanSpace.single i 1)
    ∀ z, GKEK.kineticTransport fδ z - GKEK.lapP fδ z =
      divF₁δ z + F₂δ z - mδ z := by
  intro ρδ fδ F₁δ F₂δ mδ divF₁δ x
  obtain ⟨hρδcompact, hρδsmooth⟩ :=
    krLemRepSmoothing_scaledMollifier ρ hρsmooth hρcompact δ hδ
  let k := krLemRepSmoothing_kernel ρδ
  have hkInf : ContDiff ℝ ∞ (Function.uncurry k) :=
    krLemRepSmoothing_kernel_joint_contDiff ρδ hρδsmooth
  have hk1 : ContDiff ℝ 1 (Function.uncurry k) :=
    hkInf.of_le (by norm_num)
  have hF₁kernel : F₁δ = fun x => ∫ w, k x w • F₁ w ∂volume := by
    funext x
    have hchange := group_mollify_eq_kernel_integral F₁ hF₁ ρδ
      hρδsmooth.continuous hρδcompact x
    simpa [F₁δ, k, krLemRepSmoothing_kernel] using hchange.2
  have hdiversion := momentum_divergence_kernel_integral F₁ hF₁ hcF₁
    k hk1
  have hdivKernel : divF₁δ = fun x =>
      ∫ w, inner ℝ (F₁ w) (GKEK.gradP (fun y => k y w) x) ∂volume := by
    funext x
    dsimp [divF₁δ]
    rw [hF₁kernel]
    simpa [k] using (hdiversion x).2
  have hF₂kernel (z : ℝ × GKEK.Phase d) :
      F₂δ z = ∫ w, F₂ w * k z w ∂volume := by
    have hchange := group_mollify_eq_kernel_integral F₂ hF₂ ρδ
      hρδsmooth.continuous hρδcompact z
    calc
      F₂δ z = ∫ a, ρδ a • F₂
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume := by
            apply integral_congr_ae
            filter_upwards with a
            simp [smul_eq_mul, mul_comm]
      _ = ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • F₂ w ∂volume :=
        hchange.2
      _ = ∫ w, F₂ w * k z w ∂volume := by
        apply integral_congr_ae
        filter_upwards with w
        simp [k, krLemRepSmoothing_kernel, smul_eq_mul, mul_comm]
  let φ : ℝ × GKEK.Phase d → ℝ := fun w => k x w
  have hφsmooth : ContDiff ℝ ∞ φ := by
    have hmap : ContDiff ℝ ∞ (fun w : ℝ × GKEK.Phase d => (x, w)) :=
      contDiff_const.prodMk contDiff_id
    exact hkInf.comp hmap
  have hφcompact : HasCompactSupport φ := by
    simpa [φ, k] using krLemRepSmoothing_kernel_hasCompactSupport
      ρδ hρδcompact x
  have hφ : GKEK.IsSmoothCompactTimePhaseTest φ := ⟨hφsmooth, hφcompact⟩
  have hpairings := integrable_mul_transport_and_lapP f φ hf hφ
  have hweak := heq φ hφ
  have hgradX : Integrable (fun w => inner ℝ (F₁ w)
      (GKEK.gradP (fun y => k y w) x)) volume := by
    simpa [k] using (hdiversion x).1
  have hgradPoint (w : ℝ × GKEK.Phase d) :
      GKEK.gradP (fun y => k y w) x = -GKEK.gradP φ w := by
    simpa [φ, k] using krLemRepSmoothing_kernel_gradP_identity
      ρδ hρδsmooth x w
  have hdivWeak : divF₁δ x =
      -∫ w, inner ℝ (F₁ w) (GKEK.gradP φ w) ∂volume := by
    rw [hdivKernel]
    calc
      (∫ w, inner ℝ (F₁ w) (GKEK.gradP (fun y => k y w) x) ∂volume) =
          ∫ w, -inner ℝ (F₁ w) (GKEK.gradP φ w) ∂volume := by
            apply integral_congr_ae
            filter_upwards with w
            rw [hgradPoint w, inner_neg_right]
      _ = -∫ w, inner ℝ (F₁ w) (GKEK.gradP φ w) ∂volume := integral_neg _
  have hF₂weak : F₂δ x = ∫ w, F₂ w * φ w ∂volume := by
    rw [hF₂kernel x]
  have hmweak : mδ x = ∫ w, φ w ∂m := by
    rfl
  have htransport := krLemRepSmoothing_smoothedTransport
    f ρδ hf hcf hρδsmooth hρδcompact x
  have htransportKernel : GKEK.kineticTransport fδ x =
      ∫ w, f w * (-GKEK.kineticTransport φ w) ∂volume := by
    rw [show fδ = (fun x => ∫ a,
        f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) x) * ρδ a ∂volume) from rfl,
      htransport]
    apply integral_congr_ae
    filter_upwards with w
    rw [krLemRepSmoothing_kernel_transport_derivative ρδ hρδsmooth x w,
      krLemRepSmoothing_kernel_transport_identity ρδ hρδsmooth x w]
  have hlap := krLemRepSmoothing_smoothedLapP
    f ρδ hf hcf hρδsmooth hρδcompact x
  have hlapKernel : GKEK.lapP fδ x =
      ∫ w, f w * GKEK.lapP φ w ∂volume := by
    rw [show fδ = (fun x => ∫ a,
        f (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) x) * ρδ a ∂volume) from rfl,
      hlap]
    apply integral_congr_ae
    filter_upwards with w
    have hpoint := krLemRepSmoothing_kernel_lapP_identity
      ρδ hρδsmooth x w
    change GKEK.lapP (fun y => k y w) x =
      GKEK.lapP (fun y => k x y) w at hpoint
    exact congrArg (fun a => f w * a) hpoint
  calc
    GKEK.kineticTransport fδ x - GKEK.lapP fδ x =
        (∫ w, f w * (-GKEK.kineticTransport φ w) ∂volume) -
          (∫ w, f w * GKEK.lapP φ w ∂volume) := by rw [htransportKernel, hlapKernel]
    _ = ∫ w, f w * (-GKEK.kineticTransport φ w - GKEK.lapP φ w) ∂volume := by
      rw [← integral_sub hpairings.1 hpairings.2]
      congr 1
      funext w
      ring
    _ = -∫ w, inner ℝ (F₁ w) (GKEK.gradP φ w) ∂volume +
          ∫ w, F₂ w * φ w ∂volume - ∫ w, φ w ∂m := hweak
    _ = divF₁δ x + F₂δ x - mδ x := by
      rw [hdivWeak, ← hF₂weak, ← hmweak]

/-- The regularity component used by the smoothing step in the proof of the whole-space retarded
representation. -/
theorem representationSmoothingRegularities
    {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ)
    (m : Measure (ℝ × GKEK.Phase d))
    (hf : Integrable f) (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (hcF₂ : HasCompactSupport F₂) [IsFiniteMeasure m]
    (hcm : IsCompact m.support)
    (_heq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      ∫ z, f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
          ∫ z, F₂ z * φ z ∂volume - ∫ z, φ z ∂m)
    (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρsmooth : ContDiff ℝ ∞ ρ) (hρcompact : HasCompactSupport ρ)
    (_hρnonneg : ∀ z, 0 ≤ ρ z)
    (_hρmass : ∫ z, ρ z ∂volume = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      Real.rpow δ (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
    let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', f (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
    let F₁δ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      ∫ z', ρδ z' • F₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
    let F₂δ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', F₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
    let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m
    HasCompactSupport fδ ∧ HasCompactSupport F₁δ ∧ HasCompactSupport F₂δ ∧
      HasCompactSupport mδ ∧ ContDiff ℝ ∞ fδ ∧ ContDiff ℝ ∞ F₁δ ∧
      ContDiff ℝ ∞ F₂δ ∧ ContDiff ℝ ∞ mδ := by
  exact krLemRepSmoothing_regularities f F₁ F₂ m hf hF₁ hF₂ hcf hcF₁ hcF₂
    hcm ρ hρsmooth hρcompact δ hδ

private theorem krLemRepSmoothing_fundamentalIdentity
    {d : ℕ} (fδ : ℝ × GKEK.Phase d → ℝ)
    (hfδsmooth : ContDiff ℝ ∞ fδ) (hfδcompact : HasCompactSupport fδ) :
    ∀ z, ∃ hInt : Integrable (fun z' =>
      retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 *
        (GKEK.kineticTransport fδ z' - GKEK.lapP fδ z')) volume,
      fδ z = groupConvolution (fun w => retardedKernel w.1 w.2)
        (fun w => GKEK.kineticTransport fδ w - GKEK.lapP fδ w) z hInt := by
  intro z
  have htest : GKEK.IsSmoothCompactTimePhaseTest fδ := ⟨hfδsmooth, hfδcompact⟩
  obtain ⟨hInt, hEq⟩ := fundamentalIdentity fδ htest z
  exact ⟨hInt, hEq.symm⟩

/-- Compactly supported smoothing of the representation equation, proving the full target of the
smoothing step in the proof of the whole-space retarded representation. -/
theorem representationSmoothingStep
    {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ)
    (m : Measure (ℝ × GKEK.Phase d))
    (hf : Integrable f) (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (hcF₂ : HasCompactSupport F₂) [IsFiniteMeasure m]
    (hcm : IsCompact m.support)
    (heq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      ∫ z, f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
          ∫ z, F₂ z * φ z ∂volume - ∫ z, φ z ∂m)
    (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρsmooth : ContDiff ℝ ∞ ρ) (hρcompact : HasCompactSupport ρ)
    (hρnonneg : ∀ z, 0 ≤ ρ z)
    (hρmass : ∫ z, ρ z ∂volume = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      Real.rpow δ (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
    let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', f (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
    let F₁δ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      ∫ z', ρδ z' • F₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
    let F₂δ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', F₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
    let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m
    let divF₁δ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∑ i : Fin d,
        fderiv ℝ (fun p : GKEK.Pos d => F₁δ (z.1, GKEK.Phase.mk z.2.q p) i)
          z.2.p (EuclideanSpace.single i 1)
    HasCompactSupport fδ ∧ HasCompactSupport F₁δ ∧ HasCompactSupport F₂δ ∧
      HasCompactSupport mδ ∧ ContDiff ℝ ∞ fδ ∧ ContDiff ℝ ∞ F₁δ ∧
      ContDiff ℝ ∞ F₂δ ∧ ContDiff ℝ ∞ mδ ∧
      (∀ z, GKEK.kineticTransport fδ z - GKEK.lapP fδ z =
        divF₁δ z + F₂δ z - mδ z) ∧
      (∀ z, ∃ hInt : Integrable (fun z' =>
        retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 *
          (GKEK.kineticTransport fδ z' - GKEK.lapP fδ z')) volume,
        fδ z = groupConvolution (fun w => retardedKernel w.1 w.2)
          (fun w => GKEK.kineticTransport fδ w - GKEK.lapP fδ w) z hInt) := by
  intro ρδ fδ F₁δ F₂δ mδ divF₁δ
  have hregularity := representationSmoothingRegularities f F₁ F₂ m
    hf hF₁ hF₂ hcf hcF₁ hcF₂ hcm heq ρ hρsmooth hρcompact hρnonneg hρmass δ hδ
  rcases hregularity with
    ⟨hcFδ, hcF₁δ, hcF₂δ, hcmδ, hsFδ, hsF₁δ, hsF₂δ, hsmδ⟩
  have hequation := krLemRepSmoothing_smoothedEquation f F₁ F₂ m
    hf hF₁ hF₂ hcf hcF₁ hcF₂ heq ρ hρsmooth hρcompact δ hδ
  have hrepresentation := krLemRepSmoothing_fundamentalIdentity fδ hsFδ hcFδ
  exact ⟨hcFδ, hcF₁δ, hcF₂δ, hcmδ, hsFδ, hsF₁δ, hsF₂δ, hsmδ,
    hequation, hrepresentation⟩

end GKEK.Internal.Regularity

end
