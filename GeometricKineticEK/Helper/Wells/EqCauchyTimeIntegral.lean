/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemWeightedTests
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistence
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-! # Time-integrated kinetic Cauchy problem -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

private theorem cauchyTimeIntegral_gibbsLeVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU_nonneg : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity
    (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) ≤ volume
  calc
    _ ≤ volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      change Real.exp (-GKEK.ham U x / ε) ≤ 1
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU_nonneg x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      rw [neg_div]
      linarith
    _ = volume := withDensity_one

set_option linter.style.haveILetI false in
private theorem cauchyTimeIntegral_locallyIntegrableOfMemLpTop
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [LocallyCompactSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (D : Set X) (hD : IsLocallyClosed D)
    (f : X → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (μ.restrict D)) :
    LocallyIntegrableOn f D μ := by
  rw [locallyIntegrableOn_iff hD]
  intro K hKD hK
  let μK : Measure X := μ.restrict K
  have hKle : μK ≤ μ.restrict D := by
    exact Measure.restrict_mono_set μ hKD
  have hfK : MemLp f (⊤ : ℝ≥0∞) μK := hf.mono_measure hKle
  letI instCauchyTimeIntegralFiniteRestrict : IsFiniteMeasure μK := ⟨by
    simpa [μK] using hK.measure_lt_top⟩
  exact hfK.integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem cauchyTimeIntegral_locallyIntegrableOfMemLpTop_domination
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [LocallyCompactSpace X]
    (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    (D : Set X) (hD : IsLocallyClosed D) (f : X → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞) (ν.restrict D)) (hνμ : ν ≤ μ) :
    LocallyIntegrableOn f D ν := by
  rw [locallyIntegrableOn_iff hD]
  intro K hKD hK
  let νK : Measure X := ν.restrict K
  have hνK : νK ≤ ν.restrict D := Measure.restrict_mono_set ν hKD
  have hfK : MemLp f (⊤ : ℝ≥0∞) νK := hf.mono_measure hνK
  have hKfinite : ν K < (⊤ : ℝ≥0∞) := by
    calc
      ν K ≤ μ K := hνμ K
      _ < ⊤ := IsFiniteMeasureOnCompacts.lt_top_of_isCompact hK
  letI instCauchyTimeIntegralFiniteRestrict : IsFiniteMeasure νK :=
    ⟨by simpa [νK] using hKfinite⟩
  exact hfK.integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem cauchyTimeIntegral_timeAverageLocallyIntegrable {d : ℕ}
    (T a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T)
    (F : ℝ × GKEK.Phase d → ℝ)
    (hF : MemLp F (⊤ : ℝ≥0∞)
      (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))) :
    LocallyIntegrableOn
      (fun x => ∫ t in Icc a b, F (t, x) ∂volume)
      Set.univ volume := by
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKsub hK
  let μt : Measure ℝ := volume.restrict (Ioo a b)
  let ν : Measure (GKEK.Phase d) := volume.restrict K
  let μ : Measure (ℝ × GKEK.Phase d) := μt.prod ν
  have htime : Ioo a b ⊆ Ioo 0 T := by
    intro t ht
    exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hset : Ioo a b ×ˢ K ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨htime ht, Set.mem_univ _⟩
  have hμle : μ ≤ volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    have hμeq : μ = volume.restrict (Ioo a b ×ˢ K) := by
      simpa [μ, μt, ν, Measure.volume_eq_prod] using
        (Measure.prod_restrict (μ := volume) (ν := volume) (Ioo a b) K)
    rw [hμeq]
    rw [Measure.volume_eq_prod]
    exact Measure.restrict_mono_set (volume.prod volume) hset
  have hFμ : MemLp F (⊤ : ℝ≥0∞) μ := hF.mono_measure hμle
  letI instCauchyTimeIntegralFiniteTime : IsFiniteMeasure μt := ⟨by
    simp [μt]⟩
  letI instCauchyTimeIntegralFiniteSpace : IsFiniteMeasure ν := ⟨by
    simpa [ν] using hK.measure_lt_top⟩
  have hFμInt : Integrable F μ := hFμ.integrable (by norm_num)
  have hHInt : Integrable
      (fun x => ∫ t in Ioo a b, F (t, x) ∂volume) ν := by
    simpa [μ, μt, ν] using hFμInt.swap.integral_prod_left
  have hH : IntegrableOn
      (fun x => ∫ t in Icc a b, F (t, x) ∂volume) K volume := by
    have hEq : (fun x => ∫ t in Icc a b, F (t, x) ∂volume) =ᵐ[ν]
        (fun x => ∫ t in Ioo a b, F (t, x) ∂volume) := by
      filter_upwards [] with x
      simp [integral_Icc_eq_integral_Ioo]
    exact hHInt.congr hEq.symm
  exact hH

private theorem cauchyTimeIntegral_integralEqOfTSupportSubset
    {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hfs : tsupport f ⊆ s) :
    ∫ t, f t ∂volume = ∫ t in s, f t ∂volume := by
  have hEq : f =ᵐ[volume] s.indicator f := by
    filter_upwards [] with t
    by_cases ht : t ∈ s
    · simp [ht]
    · have hnot : t ∉ tsupport f := fun h => ht (hfs h)
      have hnotSupport : t ∉ Function.support f := by
        intro h
        exact hnot (subset_tsupport (f := f) h)
      simp [Set.indicator, ht, Function.notMem_support.mp hnotSupport]
  rw [← MeasureTheory.integral_indicator hs]
  exact MeasureTheory.integral_congr_ae hEq

private theorem cauchyTimeIntegral_weakLineDerivativeOfTestIdentity
    {a b : ℝ} (F F' : ℝ → ℝ)
    (hF : LocallyIntegrableOn F (Ioo a b) volume)
    (hF' : LocallyIntegrableOn F' (Ioo a b) volume)
    (hidentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a b →
      ∫ t in Ioo a b, -(deriv θ t * F t) ∂volume =
        ∫ t in Ioo a b, θ t * F' t ∂volume) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ F F' 1 := by
  classical
  apply TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
  refine ⟨inferInstance, hF, hF', fun ψ => ?_⟩
  let θ : ℝ → ℝ := ψ
  have hθcd : ContDiff ℝ ∞ θ := by simpa [θ] using ψ.contDiff
  have hθcompact : HasCompactSupport θ := by simpa [θ] using ψ.hasCompactSupport
  have hθsupport : tsupport θ ⊆ Ioo a b := by simpa [θ] using ψ.tsupport_subset
  have hDsupport : tsupport (deriv θ) ⊆ Ioo a b :=
    tsupport_deriv_subset.trans hθsupport
  have hprodD : tsupport (fun t => deriv θ t * F t) ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans hDsupport
  have hprodF' : tsupport (fun t => θ t * F' t) ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans hθsupport
  have hD := cauchyTimeIntegral_integralEqOfTSupportSubset
    measurableSet_Ioo hprodD
  have hF' := cauchyTimeIntegral_integralEqOfTSupportSubset
    measurableSet_Ioo hprodF'
  have htest := hidentity θ hθcd hθcompact hθsupport
  have htest' :
      ∫ t in Ioo a b, deriv θ t * F t ∂volume =
        -(∫ t in Ioo a b, θ t * F' t ∂volume) := by
    calc
      _ = -∫ t in Ioo a b, -(deriv θ t * F t) ∂volume := by
        simp [MeasureTheory.integral_neg]
      _ = _ := congrArg Neg.neg htest
  have hline (t : ℝ) : lineDeriv ℝ (ψ : ℝ → ℝ) t 1 = deriv θ t := by
    dsimp [θ, lineDeriv]
    simpa using (deriv_comp_const_add (ψ : ℝ → ℝ) t 0)
  calc
    ∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • F t ∂volume =
        ∫ t, deriv θ t * F t ∂volume := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with t
      rw [hline t]
      simp [smul_eq_mul]
    _ = ∫ t in Ioo a b, deriv θ t * F t ∂volume := hD
    _ = -(∫ t in Ioo a b, θ t * F' t ∂volume) := htest'
    _ = -(∫ t, (ψ t) • F' t ∂volume) := by
      rw [← hF']
      simp [θ, smul_eq_mul]

private theorem cauchyTimeIntegral_weakIntervalEndpoint
    {a b : ℝ} (hab : a < b) (F F' : ℝ → ℝ)
    (hFcont : ContinuousOn F (Icc a b))
    (hF : LocallyIntegrableOn F (Ioo a b) volume)
    (hF'int : IntegrableOn F' (Ioo a b) volume)
    (hidentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a b →
      ∫ t in Ioo a b, -(deriv θ t * F t) ∂volume =
        ∫ t in Ioo a b, θ t * F' t ∂volume) :
    F b - F a = ∫ t in Icc a b, F' t ∂volume := by
  have hF'loc : LocallyIntegrableOn F' (Ioo a b) volume :=
    hF'int.locallyIntegrableOn
  have hweak := cauchyTimeIntegral_weakLineDerivativeOfTestIdentity
    F F' hF hF'loc hidentity
  obtain ⟨v, hvcont, hveq⟩ := hweak.exists_continuousOn_ae_eq hF'int
  have hveq' : F =ᵐ[volume.restrict (Icc a b)] v := by
    have hrestrict : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    rw [hrestrict]
    exact hveq
  have hEqOn : EqOn F v (Icc a b) :=
    Measure.eqOn_of_ae_eq hveq' hFcont hvcont (by
      rw [closure_interior_Icc hab.ne])
  have hFTC := hweak.integral_eq_sub hF'int hvcont hveq
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
  have hIcc : ∫ t in Icc a b, F' t ∂volume = ∫ t in a..b, F' t := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
  have hA : v a = F a := (hEqOn ⟨le_rfl, hab.le⟩).symm
  have hB : v b = F b := (hEqOn ⟨hab.le, le_rfl⟩).symm
  rw [← hIcc, hA, hB] at hFTC
  linarith

set_option linter.style.haveILetI false in
private theorem cauchyTimeIntegral_integrableMulPhaseFunction {d : ℕ}
    (T : ℝ) (F : ℝ × GKEK.Phase d → ℝ)
    (hF : MemLp F (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (b : GKEK.Phase d → ℝ) (hb : MemLp b (⊤ : ℝ≥0∞) volume)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hbsupport : Function.support b ⊆ K) :
    Integrable (fun z : ℝ × GKEK.Phase d => F z * b z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let ν : Measure (GKEK.Phase d) := volume.restrict K
  let μK : Measure (ℝ × GKEK.Phase d) := μt.prod ν
  have hKmeasure : μK ≤ (volume.restrict (Ioo 0 T)).prod volume := by
    dsimp [μK, μt, ν]
    exact Measure.prod_mono (μ := volume.restrict (Ioo 0 T))
      (ν := volume.restrict K) (μ' := volume.restrict (Ioo 0 T))
      (ν' := volume) le_rfl Measure.restrict_le_self
  have hFK : MemLp F (⊤ : ℝ≥0∞) μK := hF.mono_measure hKmeasure
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × GKEK.Phase d → GKEK.Phase d)
      μK ν := by
    simpa [μK, μt, ν] using
      (Measure.quasiMeasurePreserving_snd (μ := μt) (ν := ν))
  have hbLift : MemLp (fun z : ℝ × GKEK.Phase d => b z.2)
      (⊤ : ℝ≥0∞) μK := by
    have hbν : MemLp b (⊤ : ℝ≥0∞) ν := hb.mono_measure Measure.restrict_le_self
    have hbsm : AEStronglyMeasurable b ν := hbν.aestronglyMeasurable
    have hbliftSm : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => b z.2) μK :=
      hbsm.comp_quasiMeasurePreserving hsnd
    have haeBound : ∀ᵐ x ∂ν, ‖b x‖ ≤ lpNorm b (⊤ : ℝ≥0∞) volume :=
      ae_mono Measure.restrict_le_self (ae_le_lpNorm_exponent_top hb)
    have hbBound : ∀ᵐ z ∂μK, ‖b z.2‖ ≤ lpNorm b (⊤ : ℝ≥0∞) volume := by
      filter_upwards [hsnd.ae haeBound] with z hz
      exact hz
    exact memLp_top_of_bound hbliftSm _ hbBound
  have hprod : MemLp (fun z : ℝ × GKEK.Phase d => F z * b z.2)
      (⊤ : ℝ≥0∞) μK := by
    change MemLp (F * (fun z : ℝ × GKEK.Phase d => b z.2)) (⊤ : ℝ≥0∞) μK
    exact hFK.mul hbLift
  letI instCauchyTimeIntegralFiniteTime : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  letI instCauchyTimeIntegralFiniteSpace : IsFiniteMeasure ν := by
    exact ⟨by simpa [ν] using hK.measure_lt_top⟩
  letI instCauchyTimeIntegralFiniteProduct : IsFiniteMeasure μK := by
    dsimp [μK]
    infer_instance
  have hprodInt : Integrable (fun z : ℝ × GKEK.Phase d => F z * b z.2) μK :=
    hprod.integrable (by norm_num)
  have hμeq : μK = ((volume.restrict (Ioo 0 T)).prod volume).restrict
      (Set.univ ×ˢ K) := by
    simpa [μK, μt, ν, Measure.restrict_univ] using
      (Measure.prod_restrict (μ := volume.restrict (Ioo 0 T)) (ν := volume)
        (Set.univ : Set ℝ) K)
  have hOn : IntegrableOn (fun z : ℝ × GKEK.Phase d => F z * b z.2)
      (Set.univ ×ˢ K) ((volume.restrict (Ioo 0 T)).prod volume) := by
    change Integrable (fun z : ℝ × GKEK.Phase d => F z * b z.2)
      (((volume.restrict (Ioo 0 T)).prod volume).restrict (Set.univ ×ˢ K))
    rw [← hμeq]
    exact hprodInt
  have hsupport : Function.support (fun z : ℝ × GKEK.Phase d => F z * b z.2) ⊆
      (Set.univ ×ˢ K) := by
    rintro ⟨t, x⟩ hx
    have hbx : b x ≠ 0 := by
      intro hzero
      apply hx
      simp [hzero]
    exact ⟨Set.mem_univ _, hbsupport (Function.mem_support.mpr hbx)⟩
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hOn

private theorem cauchyTimeIntegral_hamiltonianContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) :
    Continuous (GKEK.ham U) := by
  have hU : Continuous U := hU_lip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  unfold GKEK.ham
  exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)

private theorem cauchyTimeIntegral_volumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hU_lip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hham : Continuous (GKEK.ham U) := cauchyTimeIntegral_hamiltonianContinuous U hU_lip
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε))).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards [] with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  simpa [GKEK.gibbs] using
    (MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos)

private theorem cauchyTimeIntegral_volumeLeGibbsOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU_lip : LocallyLipschitz U)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ volume.restrict K ≤ c • GKEK.gibbs U ε := by
  have hham : Continuous (GKEK.ham U) := cauchyTimeIntegral_hamiltonianContinuous U hU_lip
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hham.continuousOn
  let M : ℝ := max B 0
  let m : ℝ := Real.exp (-M / ε)
  have hm : 0 < m := Real.exp_pos _
  have hρ : ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
    intro x hx
    dsimp [m, GKEK.gibbsDensity]
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right hε).2
    have hhamx : GKEK.ham U x ≤ M := (le_abs_self _).trans <|
      (hB x hx).trans (le_max_left _ _)
    linarith
  let ρ : GKEK.Phase d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  let ρm : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (m⁻¹) * ρ x
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp
      ((continuous_neg.comp hham).div_const ε)
  have hρmeas : Measurable ρ := ENNReal.measurable_ofReal.comp hρcont.measurable
  have hc : ENNReal.ofReal (m⁻¹) ≠ ⊤ := by simp
  have hpoint : ∀ x, K.indicator (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) x ≤ ρm x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hreal : 1 ≤ m⁻¹ * GKEK.gibbsDensity U ε x := by
        calc
          1 = m⁻¹ * m := by field_simp [ne_of_gt hm]
          _ ≤ m⁻¹ * GKEK.gibbsDensity U ε x :=
            mul_le_mul_of_nonneg_left (hρ x hx) (inv_nonneg.mpr hm.le)
      have hnonneg : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m⁻¹) *
        ENNReal.ofReal (GKEK.gibbsDensity U ε x)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hnonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hx, ρm, ρ]
  have hmeasure : volume.restrict K ≤ ENNReal.ofReal (m⁻¹) • GKEK.gibbs U ε := by
    calc
      volume.restrict K = volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) :=
        (MeasureTheory.withDensity_indicator_one hK.measurableSet).symm
      _ ≤ volume.withDensity ρm := MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal (m⁻¹) • GKEK.gibbs U ε := by
        change volume.withDensity (ENNReal.ofReal (m⁻¹) • ρ) = _
        rw [MeasureTheory.withDensity_smul _ hρmeas]
        simp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
  exact ⟨ENNReal.ofReal (m⁻¹), hc, hmeasure⟩

private theorem cauchyTimeIntegral_sliceLocallyIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU_lip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (hf : MemLp f (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    LocallyIntegrableOn f Set.univ volume := by
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKsub hK
  obtain ⟨c, hc, hvolume⟩ :=
    cauchyTimeIntegral_volumeLeGibbsOnCompact U ε hε hU_lip K hK
  have hfK : MemLp f (2 : ℝ≥0∞) (volume.restrict K) :=
    hf.of_measure_le_smul hc hvolume
  set_option linter.style.haveILetI false in
  letI instCauchyTimeIntegralFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact hfK.integrable (by norm_num)

private theorem cauchyTimeIntegral_locallyMemLpGibbs {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU_lip : LocallyLipschitz U)
    (f : GKEK.Phase d → E)
    (hf : MemLp f (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    GKEK.LocallyMemLpOn volume Set.univ f := by
  intro K hK hKsub
  obtain ⟨c, hc, hvolume⟩ :=
    cauchyTimeIntegral_volumeLeGibbsOnCompact U ε hε hU_lip K hK
  exact hf.of_measure_le_smul hc hvolume

private theorem cauchyTimeIntegral_ordinaryWeakForm {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    GKEK.OrdinaryKineticCauchyWeakForm direction U γ ε T f g κ u := by
  rcases hsol with ⟨⟨_, hdata⟩, hbounded, _, _, _, _, hweak⟩
  rcases hdata with ⟨hfBound, hgBound, hκBound, _⟩
  have hGibbs : GKEK.gibbs U ε ≤ volume :=
    cauchyTimeIntegral_gibbsLeVolume U ε hε hU_nonneg
  have hfTop : MemLp f (⊤ : ℝ≥0∞) (volume.restrict Set.univ) := by
    simpa [GKEK.EssentiallyBoundedOn] using hfBound
  have hfLIvol : LocallyIntegrableOn f Set.univ volume :=
    cauchyTimeIntegral_locallyIntegrableOfMemLpTop volume Set.univ
      isOpen_univ.isLocallyClosed f hfTop
  have hfTopGibbs : MemLp f (⊤ : ℝ≥0∞)
      ((GKEK.gibbs U ε).restrict Set.univ) :=
    hfTop.mono_measure (Measure.restrict_mono Set.Subset.rfl hGibbs)
  have hfLIgibbs : LocallyIntegrableOn f Set.univ (GKEK.gibbs U ε) :=
    cauchyTimeIntegral_locallyIntegrableOfMemLpTop_domination volume
      (GKEK.gibbs U ε) Set.univ isOpen_univ.isLocallyClosed f hfTopGibbs hGibbs
  let O : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let C : Set (ℝ × GKEK.Phase d) := Icc 0 T ×ˢ Set.univ
  have htime : volume.restrict (Ioo (0 : ℝ) T) = volume.restrict (Icc 0 T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hOmeasure : volume.restrict O = (volume.restrict (Ioo 0 T)).prod volume := by
    change (volume.prod volume).restrict O = _
    simpa [O] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume)
        (Ioo (0 : ℝ) T)).symm
  have hCmeasure : volume.restrict C = (volume.restrict (Icc 0 T)).prod volume := by
    change (volume.prod volume).restrict C = _
    simpa [C] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume)
        (Icc (0 : ℝ) T)).symm
  have hOCmeasure : volume.restrict O = volume.restrict C := by
    rw [hOmeasure, hCmeasure, htime]
  have hgTop : MemLp g (⊤ : ℝ≥0∞) (volume.restrict C) := by
    change MemLp g (⊤ : ℝ≥0∞) (volume.restrict O) at hgBound
    rw [← hOCmeasure]
    exact hgBound
  have huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      (volume.restrict C) := by
    exact hbounded
  have hκTop : MemLp κ (⊤ : ℝ≥0∞) (volume.restrict Set.univ) := by
    simpa [GKEK.EssentiallyBoundedOn] using hκBound
  have hκLift : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2)
      (⊤ : ℝ≥0∞) ((volume.restrict (Icc 0 T)).prod volume) := by
    simpa [Measure.restrict_univ] using hκTop.comp_snd (volume.restrict (Icc 0 T))
  have huProd : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Icc 0 T)).prod volume) := by
    rw [← hCmeasure]
    exact huTop
  have hκuTop : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) (volume.restrict C) := by
    rw [hCmeasure]
    change MemLp ((fun z : ℝ × GKEK.Phase d => κ z.2) * Function.uncurry u)
      (⊤ : ℝ≥0∞) ((volume.restrict (Icc 0 T)).prod volume)
    exact hκLift.mul huProd
  have hVolGibbs :
      (volume : Measure ℝ).prod (GKEK.gibbs U ε) ≤
        (volume : Measure (ℝ × GKEK.Phase d)) := by
    calc
      (volume : Measure ℝ).prod (GKEK.gibbs U ε) ≤
          (volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)) := by
        exact Measure.prod_mono le_rfl hGibbs
      _ = volume := (Measure.volume_eq_prod ℝ (GKEK.Phase d)).symm
  have hGibbsClosed : (volume.prod (GKEK.gibbs U ε)).restrict C ≤
      volume.restrict C := Measure.restrict_mono Set.Subset.rfl hVolGibbs
  have hCclosed : IsLocallyClosed C := by
    exact (isClosed_Icc.prod isClosed_univ).isLocallyClosed
  have hVolLIg : LocallyIntegrableOn g C volume :=
    cauchyTimeIntegral_locallyIntegrableOfMemLpTop
      volume C hCclosed g hgTop
  have hVolLIu : LocallyIntegrableOn (Function.uncurry u) C volume :=
    cauchyTimeIntegral_locallyIntegrableOfMemLpTop
      volume C hCclosed (Function.uncurry u) huTop
  have hVolLIκu : LocallyIntegrableOn
      (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2) C volume :=
    cauchyTimeIntegral_locallyIntegrableOfMemLpTop
      volume C hCclosed (fun z => κ z.2 * u z.1 z.2) hκuTop
  have hVolLIg' := (locallyIntegrableOn_iff hCclosed).mp hVolLIg
  have hVolLIu' := (locallyIntegrableOn_iff hCclosed).mp hVolLIu
  have hVolLIκu' := (locallyIntegrableOn_iff hCclosed).mp hVolLIκu
  have hgLI : LocallyIntegrableOn g C (volume.prod (GKEK.gibbs U ε)) := by
    rw [locallyIntegrableOn_iff hCclosed]
    intro K hKC hK
    exact (hVolLIg' K hKC hK).mono_measure hVolGibbs
  have huLI : LocallyIntegrableOn (Function.uncurry u) C
      (volume.prod (GKEK.gibbs U ε)) := by
    rw [locallyIntegrableOn_iff hCclosed]
    intro K hKC hK
    exact (hVolLIu' K hKC hK).mono_measure hVolGibbs
  have hκuLI : LocallyIntegrableOn
      (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2) C
      (volume.prod (GKEK.gibbs U ε)) := by
    rw [locallyIntegrableOn_iff hCclosed]
    intro K hKC hK
    exact (hVolLIκu' K hKC hK).mono_measure hVolGibbs
  have hEquiv :=
    (GKEK.Internal.Cauchy.weightedTests U γ ε hγ hε).2.2.1
      T hT hU_lip direction f g κ u hfLIgibbs hgLI hκuLI huLI
  exact hEquiv.mp hweak

private theorem cauchyTimeIntegral_openLebesgueBounds {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (_hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp g (⊤ : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp κ (⊤ : ℝ≥0∞) volume ∧
      MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2)
        (⊤ : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod volume) := by
  rcases hsol with ⟨⟨_, hdata⟩, hbounded, _, _, _, _, _⟩
  rcases hdata with ⟨_, hgBound, hκBound, _⟩
  let O : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let C : Set (ℝ × GKEK.Phase d) := Icc 0 T ×ˢ Set.univ
  have hOsubset : O ⊆ C := by
    rintro ⟨t, x⟩ ht
    exact ⟨⟨le_of_lt ht.1.1, le_of_lt ht.1.2⟩, Set.mem_univ _⟩
  have hOmeasure : volume.restrict O = (volume.restrict (Ioo 0 T)).prod volume := by
    change (volume.prod volume).restrict O = _
    simpa [O] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (Ioo 0 T)).symm
  have hboundOpen : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      (volume.restrict O) := by
    exact hbounded.mono_measure (Measure.restrict_mono_set volume hOsubset)
  have huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [← hOmeasure]
    exact hboundOpen
  have hgTop : MemLp g (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    change MemLp g (⊤ : ℝ≥0∞) (volume.restrict O) at hgBound
    rw [← hOmeasure]
    exact hgBound
  have hκTop : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hκBound
  have hκLift : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2)
      (⊤ : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod volume) := by
    simpa [Measure.restrict_univ] using hκTop.comp_snd (volume.restrict (Ioo 0 T))
  have hκuTop : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod volume) := by
    exact hκLift.mul huTop
  exact ⟨huTop, hgTop, hκTop, hκuTop⟩

private theorem cauchyTimeIntegral_intervalLocalIntegrability {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (_hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T)
    (W : GKEK.Phase d → ℝ)
    (hW : ∀ x, W x = ∫ t in Icc a b, u t x ∂volume) :
    LocallyIntegrableOn W Set.univ volume ∧
      LocallyIntegrableOn (fun x => ∫ t in Icc a b, g (t, x) ∂volume)
        Set.univ volume ∧
      LocallyIntegrableOn (fun x => κ x * W x) Set.univ volume := by
  rcases cauchyTimeIntegral_openLebesgueBounds direction U γ ε T _hT
      f g κ u hsol with ⟨huTop, hgTop, _, hκuTop⟩
  have hOmeasure : volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) =
      (volume.restrict (Ioo 0 T)).prod volume := by
    change (volume.prod volume).restrict _ = _
    simpa using (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume)
      (Ioo (0 : ℝ) T)).symm
  have huStrip : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))) := by
    rw [hOmeasure]
    exact huTop
  have hgStrip : MemLp g (⊤ : ℝ≥0∞)
      (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))) := by
    rw [hOmeasure]
    exact hgTop
  have hκuStrip : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞)
      (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))) := by
    rw [hOmeasure]
    exact hκuTop
  have hWavg : LocallyIntegrableOn
      (fun x => ∫ t in Icc a b, u t x ∂volume) Set.univ volume :=
    cauchyTimeIntegral_timeAverageLocallyIntegrable T a b ha hb
      (Function.uncurry u) huStrip
  have hgavg : LocallyIntegrableOn
      (fun x => ∫ t in Icc a b, g (t, x) ∂volume) Set.univ volume :=
    cauchyTimeIntegral_timeAverageLocallyIntegrable T a b ha hb g hgStrip
  have hκWavg : LocallyIntegrableOn
      (fun x => ∫ t in Icc a b, κ x * u t x ∂volume) Set.univ volume :=
    cauchyTimeIntegral_timeAverageLocallyIntegrable T a b ha hb
      (fun z => κ z.2 * u z.1 z.2) hκuStrip
  have hWli : LocallyIntegrableOn W Set.univ volume :=
    (locallyIntegrableOn_congr (Filter.Eventually.of_forall hW)).2 hWavg
  have hκeq : (fun x => κ x * W x) = fun x => ∫ t in Icc a b, κ x * u t x ∂volume := by
    funext x
    calc
      κ x * W x = κ x * (∫ t in Icc a b, u t x ∂volume) := by rw [hW x]
      _ = ∫ t in Icc a b, κ x * u t x ∂volume := (integral_const_mul _ _).symm
  have hκWli : LocallyIntegrableOn (fun x => κ x * W x) Set.univ volume :=
    (locallyIntegrableOn_congr
      (Filter.Eventually.of_forall (fun x => congrFun hκeq x))).2 hκWavg
  exact ⟨hWli, hgavg, hκWli⟩

/-- A separated time--phase test factors the spatial formal adjoint by its time factor.
The proof checks the momentum gradients and Laplacian directly. -/
private theorem cauchyTimeIntegral_spacetimeLebesgueAdjointFactor {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (θ : ℝ → ℝ) (φ : GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (x : GKEK.Phase d) :
    GKEK.spacetimeLebesgueAdjointFor direction U γ ε
        (fun z => θ z.1 * φ z.2) (t, x) =
      θ t * GKEK.phaseLebesgueAdjointFor direction U γ ε φ x := by
  have hq : ContDiff ℝ ∞ (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) := by
    exact hφ.comp (by
      change ContDiff ℝ ∞ (fun q : GKEK.Pos d => WithLp.toLp 2 (q, x.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const))
  have hp : ContDiff ℝ ∞ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) := by
    exact hφ.comp (by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hqdiff : DifferentiableAt ℝ (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q :=
    (hq.differentiable (by simp)).differentiableAt
  have hpdiff : DifferentiableAt ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p :=
    (hp.differentiable (by simp)).differentiableAt
  have hp2 : ContDiffAt ℝ 2 (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p :=
    hp.contDiffAt.of_le (by norm_num)
  have hgradQ : GKEK.gradQ (fun z => θ z.1 * φ z.2) (t, x) =
      θ t • GKEK.gradQ (fun z => φ z.2) (t, x) := by
    simp only [GKEK.gradQ, gradient]
    rw [fderiv_const_mul hqdiff]
    simp
  have hgradP : GKEK.gradP (fun z => θ z.1 * φ z.2) (t, x) =
      θ t • GKEK.gradP (fun z => φ z.2) (t, x) := by
    simp only [GKEK.gradP, gradient]
    rw [fderiv_const_mul hpdiff]
    simp
  have hlap : GKEK.lapP (fun z => θ z.1 * φ z.2) (t, x) =
      θ t * GKEK.lapP (fun z => φ z.2) (t, x) := by
    change Laplacian.laplacian
        (θ t • (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p))) x.p =
      θ t * Laplacian.laplacian
        (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
    simpa [smul_eq_mul] using InnerProductSpace.laplacian_smul (θ t) hp2
  have hgradQtime : GKEK.gradQ (fun z => φ z.2) (t, x) =
      GKEK.gradQ (fun z => φ z.2) (0, x) := rfl
  have hgradPtime : GKEK.gradP (fun z => φ z.2) (t, x) =
      GKEK.gradP (fun z => φ z.2) (0, x) := rfl
  have hlaptime : GKEK.lapP (fun z => φ z.2) (t, x) =
      GKEK.lapP (fun z => φ z.2) (0, x) := rfl
  cases direction <;>
    simp [GKEK.spacetimeLebesgueAdjointFor, GKEK.phaseLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint, GKEK.spatialLebesgueAdjointOfAdjOp,
      hgradQ, hgradP, hlap, hgradQtime, hgradPtime, hlaptime,
      real_inner_smul_right] <;> ring_nf

/-- The time derivative of a separated test depends only on the time factor. -/
private theorem cauchyTimeIntegral_dTFactor {d : ℕ}
    (θ : ℝ → ℝ) (φ : GKEK.Phase d → ℝ)
    (t : ℝ) (hθ : DifferentiableAt ℝ θ t) (x : GKEK.Phase d) :
    GKEK.dT (fun z => θ z.1 * φ z.2) (t, x) = deriv θ t * φ x := by
  change deriv (fun s : ℝ => θ s * φ x) t = deriv θ t * φ x
  rw [deriv_mul_const hθ]

set_option linter.style.haveILetI false in
private theorem cauchyTimeIntegral_separatedTestIdentity {d : ℕ}
    (T : ℝ) (_hT : 0 < T) (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ)
    (g : ℝ × GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hweak : GKEK.OrdinaryKineticCauchyWeakForm direction U γ ε T
      f g κ u)
    (huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hgTop : MemLp g (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hκuTop : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod volume))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo 0 T →
      ∫ t in Ioo 0 T, -(deriv θ t * ∫ x, u t x * φ x ∂volume) ∂volume =
        ∫ t in Ioo 0 T, θ t *
          (∫ x, g (t, x) * φ x - u t x *
            (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) -
              κ x * u t x * φ x ∂volume) ∂volume := by
  classical
  intro θ hθ hθcompact hθsupport
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μA : Measure (ℝ × GKEK.Phase d) := μT.prod volume
  let A : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let O : GKEK.Phase d → ℝ := fun x =>
    -GKEK.phaseLebesgueAdjointFor direction U γ ε φ x
  let E : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * φ z.2
  let F₁ : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * O z.2
  let F₂ : ℝ × GKEK.Phase d → ℝ := fun z => κ z.2 * u z.1 z.2 * φ z.2
  let H : ℝ × GKEK.Phase d → ℝ := fun z => g z * φ z.2
  have hφtop : MemLp φ (⊤ : ℝ≥0∞) volume :=
    hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2 volume
  have hOpData := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε Set.univ isOpen_univ
    (by simpa using hU_lip.locallyLipschitzOn) direction φ hφ (by simp)
  rcases hOpData with ⟨_, hOmeas, _, hOsupport,
    ⟨C, hCnonneg, hOcompactBound⟩⟩
  have hOaeBound : ∀ᵐ x ∂volume, x ∈ tsupport φ → ‖O x‖ ≤ C := by
    filter_upwards [(ae_restrict_iff' hφ.2.measurableSet).mp hOcompactBound]
      with x hxK
    intro hx
    exact (hxK hx).2
  have hObound : ∀ᵐ x ∂volume, ‖O x‖ ≤ C := by
    filter_upwards [hOaeBound] with x hx
    by_cases hxin : x ∈ tsupport φ
    · exact hx hxin
    · have hnot : x ∉ Function.support O := by
        intro hmem
        exact hxin (hOsupport (subset_tsupport O hmem))
      simpa [O, Function.notMem_support.mp hnot] using hCnonneg
  have hOtop : MemLp O (⊤ : ℝ≥0∞) volume :=
    memLp_top_of_bound hOmeas.aestronglyMeasurable C hObound
  have hK : IsCompact (tsupport φ) := hφ.2
  have hφsupport : Function.support φ ⊆ tsupport φ := subset_tsupport φ
  have hOsupportFun : Function.support O ⊆ tsupport φ :=
    subset_tsupport O |>.trans hOsupport
  have hE : Integrable E μA := by
    exact cauchyTimeIntegral_integrableMulPhaseFunction T
      (Function.uncurry u) huTop φ hφtop (tsupport φ) hK hφsupport
  have hF₁ : Integrable F₁ μA := by
    exact cauchyTimeIntegral_integrableMulPhaseFunction T
      (Function.uncurry u) huTop O hOtop (tsupport φ) hK hOsupportFun
  have hF₂ : Integrable F₂ μA := by
    exact cauchyTimeIntegral_integrableMulPhaseFunction T
      (fun z => κ z.2 * u z.1 z.2) hκuTop φ hφtop
      (tsupport φ) hK hφsupport
  have hH : Integrable H μA := by
    exact cauchyTimeIntegral_integrableMulPhaseFunction T g hgTop φ hφtop
      (tsupport φ) hK hφsupport
  obtain ⟨Cθ, hCθ⟩ := hθ.continuous.bounded_above_of_compact_support hθcompact
  obtain ⟨Cθ', hCθ'⟩ :=
    (hθ.continuous_deriv (by norm_num)).bounded_above_of_compact_support hθcompact.deriv
  have hθmeas : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => θ z.1) μA :=
    (hθ.continuous.comp continuous_fst).aestronglyMeasurable
  have hθderivMeas : AEStronglyMeasurable
      (fun z : ℝ × GKEK.Phase d => deriv θ z.1) μA :=
    ((hθ.continuous_deriv (by norm_num)).comp continuous_fst).aestronglyMeasurable
  have hθbound : ∀ᵐ z ∂μA, ‖θ z.1‖ ≤ Cθ :=
    Filter.Eventually.of_forall fun z => hCθ z.1
  have hθderivBound : ∀ᵐ z ∂μA, ‖deriv θ z.1‖ ≤ Cθ' :=
    Filter.Eventually.of_forall fun z => hCθ' z.1
  have hEθ : Integrable (fun z => deriv θ z.1 * E z) μA := by
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using
      hE.bdd_mul hθderivMeas hθderivBound
  have hF₁θ : Integrable (fun z => θ z.1 * F₁ z) μA := by
    simpa [F₁, mul_comm, mul_left_comm, mul_assoc] using hF₁.bdd_mul hθmeas hθbound
  have hF₂θ : Integrable (fun z => θ z.1 * F₂ z) μA := by
    simpa [F₂, mul_comm, mul_left_comm, mul_assoc] using hF₂.bdd_mul hθmeas hθbound
  have hHθ : Integrable (fun z => θ z.1 * H z) μA := by
    simpa [H, mul_comm, mul_left_comm, mul_assoc] using hH.bdd_mul hθmeas hθbound
  let ψ : ℝ × GKEK.Phase d → ℝ := fun z => θ z.1 * φ z.2
  have hψcd : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact (hθ.comp contDiff_fst).mul (hφ.1.comp contDiff_snd)
  have hψsupport : Function.support ψ ⊆ tsupport θ ×ˢ tsupport φ := by
    intro z hz
    have hzts : z ∈ tsupport ψ := subset_tsupport ψ hz
    constructor
    · have hleft : z ∈ tsupport (fun y : ℝ × GKEK.Phase d => θ y.1) := by
        simpa [ψ] using tsupport_mul_subset_left hzts
      exact tsupport_comp_subset_preimage θ continuous_fst hleft
    · have hright : z ∈ tsupport (fun y : ℝ × GKEK.Phase d => φ y.2) := by
        simpa [ψ] using tsupport_mul_subset_right hzts
      exact tsupport_comp_subset_preimage φ continuous_snd hright
  have hψcompact : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (hθcompact.prod hφ.2) hψsupport
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := ⟨hψcd, hψcompact⟩
  have hψA : tsupport ψ ⊆ A := by
    intro z hz
    have hleft : z ∈ tsupport (fun y : ℝ × GKEK.Phase d => θ y.1) :=
      tsupport_mul_subset_left hz
    have hzpre : z ∈ Prod.fst ⁻¹' tsupport θ :=
      tsupport_comp_subset_preimage θ continuous_fst hleft
    exact ⟨hθsupport hzpre, Set.mem_univ _⟩
  have hθzero : θ 0 = 0 := by
    have hnot : (0 : ℝ) ∉ tsupport θ := fun h =>
      (lt_irrefl (0 : ℝ)) (hθsupport h).1
    have hnot' : (0 : ℝ) ∉ Function.support θ := fun hm =>
      hnot (subset_tsupport θ hm)
    exact Function.notMem_support.mp hnot'
  have hdisj : Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    apply Set.disjoint_left.mpr
    rintro ⟨t, x⟩ hz ⟨ht, _⟩
    change t = T at ht
    subst t
    exact (lt_irrefl T) (hψA hz).1.2
  have hweakEq := hweak ψ ⟨hψtest, hdisj⟩
  have hμEq : μA = (volume.prod volume).restrict A := by
    simpa [μA, μT, A] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (Ioo 0 T))
  have hPair :
      (∫ z in A, u z.1 z.2 *
        (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor
          direction U γ ε ψ z + κ z.2 * ψ z) ∂(volume.prod volume)) =
      ∫ z, (-(deriv θ z.1 * E z) + θ z.1 * F₁ z + θ z.1 * F₂ z) ∂μA := by
    calc
      _ = ∫ z, u z.1 z.2 *
          (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor
            direction U γ ε ψ z + κ z.2 * ψ z) ∂μA := by rw [← hμEq]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        have hdt : GKEK.dT ψ z = deriv θ z.1 * φ z.2 := by
          simpa [ψ] using cauchyTimeIntegral_dTFactor θ φ z.1
            ((hθ.differentiable (by simp)).differentiableAt) z.2
        have hop : GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z =
            θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε φ z.2 := by
          simpa [ψ] using cauchyTimeIntegral_spacetimeLebesgueAdjointFactor
            direction U γ ε θ φ hφ.1 z.1 z.2
        rw [hdt, hop]
        simp only [E, F₁, F₂, O]
        ring
  have hSource :
      (∫ z in A, g z * ψ z ∂(volume.prod volume)) =
        ∫ z, θ z.1 * H z ∂μA := by
    calc
      _ = ∫ z, g z * ψ z ∂μA := by rw [← hμEq]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        simp [ψ, H]
        ring
  have hweakProduct :
      (∫ z, (-(deriv θ z.1 * E z) + θ z.1 * F₁ z + θ z.1 * F₂ z) ∂μA) =
        ∫ z, θ z.1 * H z ∂μA := by
    have hinitial : (∫ x, f x * ψ (0, x) ∂volume) = 0 := by
      have hzero : ∀ x, ψ (0, x) = 0 := by
        intro x
        simp [ψ, hθzero]
      simp [hzero]
    calc
      _ = ∫ z in A, u z.1 z.2 *
          (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor
            direction U γ ε ψ z + κ z.2 * ψ z) ∂(volume.prod volume) := hPair.symm
      _ = _ := by
        have hOrigInt : Integrable
            (fun z => u z.1 z.2 *
              (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor
                direction U γ ε ψ z + κ z.2 * ψ z)) μA := by
          refine (hEθ.neg.add (hF₁θ.add hF₂θ)).congr ?_
          filter_upwards [] with z
          have hdt : GKEK.dT ψ z = deriv θ z.1 * φ z.2 := by
            simpa [ψ] using cauchyTimeIntegral_dTFactor θ φ z.1
              ((hθ.differentiable (by simp)).differentiableAt) z.2
          have hop : GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z =
              θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε φ z.2 := by
            simpa [ψ] using cauchyTimeIntegral_spacetimeLebesgueAdjointFactor
              direction U γ ε θ φ hφ.1 z.1 z.2
          rw [hdt, hop]
          simp [ψ, E, F₁, F₂, O]
          ring
        have hLeftIter :
            (∫ z in A, u z.1 z.2 *
              (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor
                direction U γ ε ψ z + κ z.2 * ψ z) ∂(volume.prod volume)) =
              ∫ t in Ioo 0 T, ∫ x, u t x *
                (-GKEK.dT ψ (t, x) - GKEK.spacetimeLebesgueAdjointFor
                  direction U γ ε ψ (t, x) + κ x * ψ (t, x)) ∂volume ∂volume := by
          calc
            _ = ∫ z, u z.1 z.2 *
                (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor
                  direction U γ ε ψ z + κ z.2 * ψ z) ∂μA := by rw [← hμEq]
            _ = _ := integral_prod _ hOrigInt
        have hSrcInt : Integrable (fun z => g z * ψ z) μA := by
          refine hHθ.congr ?_
          filter_upwards [] with z
          simp [ψ, H]
          ring
        have hSourceIter :
            (∫ z in A, g z * ψ z ∂(volume.prod volume)) =
              ∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂volume ∂volume := by
          calc
            _ = ∫ z, g z * ψ z ∂μA := by rw [← hμEq]
            _ = _ := integral_prod _ hSrcInt
        have hweak' := by simpa [hinitial] using hweakEq
        exact hLeftIter.trans (hweak'.trans hSourceIter.symm)
      _ = _ := hSource
  have hEprod :
      (∫ z, deriv θ z.1 * E z ∂μA) =
        ∫ t in Ioo 0 T, deriv θ t * (∫ x, u t x * φ x ∂volume) ∂volume := by
    calc
      _ = ∫ t, ∫ x, deriv θ t * E (t, x) ∂volume ∂μT := integral_prod _ hEθ
      _ = _ := by simp [μT, E, integral_const_mul]
  have hF₁prod :
      (∫ z, θ z.1 * F₁ z ∂μA) =
        ∫ t in Ioo 0 T, θ t * (∫ x, u t x * O x ∂volume) ∂volume := by
    calc
      _ = ∫ t, ∫ x, θ t * F₁ (t, x) ∂volume ∂μT := integral_prod _ hF₁θ
      _ = _ := by simp [μT, F₁, O, integral_const_mul, integral_neg, mul_neg]
  have hF₂prod :
      (∫ z, θ z.1 * F₂ z ∂μA) =
        ∫ t in Ioo 0 T, θ t * (∫ x, κ x * u t x * φ x ∂volume) ∂volume := by
    calc
      _ = ∫ t, ∫ x, θ t * F₂ (t, x) ∂volume ∂μT := integral_prod _ hF₂θ
      _ = _ := by simp [μT, F₂, integral_const_mul]
  have hHprod :
      (∫ z, θ z.1 * H z ∂μA) =
        ∫ t in Ioo 0 T, θ t * (∫ x, g (t, x) * φ x ∂volume) ∂volume := by
    calc
      _ = ∫ t, ∫ x, θ t * H (t, x) ∂volume ∂μT := integral_prod _ hHθ
      _ = _ := by simp [μT, H, integral_const_mul]
  have hEeq :
      (∫ z, deriv θ z.1 * E z ∂μA) =
        (∫ z, θ z.1 * F₁ z ∂μA) +
          (∫ z, θ z.1 * F₂ z ∂μA) -
            (∫ z, θ z.1 * H z ∂μA) := by
    have hsplit' :
        (∫ z, (-(deriv θ z.1 * E z) + θ z.1 * F₁ z + θ z.1 * F₂ z) ∂μA) =
          -(∫ z, deriv θ z.1 * E z ∂μA) +
            (∫ z, θ z.1 * F₁ z ∂μA) +
              (∫ z, θ z.1 * F₂ z ∂μA) := by
      calc
        _ = (∫ z, (-(deriv θ z.1 * E z) + θ z.1 * F₁ z) ∂μA) +
            ∫ z, θ z.1 * F₂ z ∂μA :=
          integral_add (hEθ.neg.add hF₁θ) hF₂θ
        _ = _ := by
          have hAdd := integral_add hEθ.neg hF₁θ
          simpa [integral_neg] using hAdd
    rw [hsplit'] at hweakProduct
    linarith
  rw [hEprod, hHprod, hF₁prod, hF₂prod] at hEeq
  have hSections : ∀ᵐ t ∂μT,
      Integrable (fun x => H (t, x)) volume ∧
      Integrable (fun x => F₁ (t, x)) volume ∧
      Integrable (fun x => F₂ (t, x)) volume := by
    filter_upwards [hH.prod_right_ae, hF₁.prod_right_ae, hF₂.prod_right_ae]
      with t hHt hF₁t hF₂t
    exact ⟨hHt, hF₁t, hF₂t⟩
  have hInnerEq :
      (fun t => θ t * ∫ x, H (t, x) - F₁ (t, x) - F₂ (t, x) ∂volume) =ᵐ[μT]
      (fun t => θ t * ∫ x, H (t, x) ∂volume -
        θ t * ∫ x, F₁ (t, x) ∂volume -
        θ t * ∫ x, F₂ (t, x) ∂volume) := by
    filter_upwards [hSections] with t ht
    have hHsubF₁subF₂ :
        ∫ x, H (t, x) - F₁ (t, x) - F₂ (t, x) ∂volume =
          (∫ x, H (t, x) ∂volume) - ∫ x, F₁ (t, x) ∂volume -
            ∫ x, F₂ (t, x) ∂volume := by
      calc
        _ = (∫ x, H (t, x) - F₁ (t, x) ∂volume) -
            ∫ x, F₂ (t, x) ∂volume := integral_sub (ht.1.sub ht.2.1) ht.2.2
        _ = _ := by rw [integral_sub ht.1 ht.2.1]
    rw [hHsubF₁subF₂]
    ring
  have hTimeH : Integrable
      (fun t => θ t * ∫ x, H (t, x) ∂volume) μT := by
    simpa [μT, H, integral_const_mul] using hHθ.integral_prod_left
  have hTimeF₁ : Integrable
      (fun t => θ t * ∫ x, F₁ (t, x) ∂volume) μT := by
    simpa [μT, F₁, integral_const_mul] using hF₁θ.integral_prod_left
  have hTimeF₂ : Integrable
      (fun t => θ t * ∫ x, F₂ (t, x) ∂volume) μT := by
    simpa [μT, F₂, integral_const_mul] using hF₂θ.integral_prod_left
  have hTimeSplit :
      (∫ t, θ t * ∫ x, H (t, x) - F₁ (t, x) - F₂ (t, x) ∂volume ∂μT) =
        (∫ t, θ t * ∫ x, H (t, x) ∂volume ∂μT) -
          (∫ t, θ t * ∫ x, F₁ (t, x) ∂volume ∂μT) -
            (∫ t, θ t * ∫ x, F₂ (t, x) ∂volume ∂μT) := by
    calc
      _ = ∫ t, (θ t * ∫ x, H (t, x) ∂volume -
          θ t * ∫ x, F₁ (t, x) ∂volume) -
          θ t * ∫ x, F₂ (t, x) ∂volume ∂μT := integral_congr_ae hInnerEq
      _ = _ := by
        calc
          _ = (∫ t, θ t * ∫ x, H (t, x) ∂volume -
              θ t * ∫ x, F₁ (t, x) ∂volume ∂μT) -
              ∫ t, θ t * ∫ x, F₂ (t, x) ∂volume ∂μT :=
            integral_sub (hTimeH.sub hTimeF₁) hTimeF₂
          _ = _ := by rw [integral_sub hTimeH hTimeF₁]
  calc
    _ = (∫ t, θ t * ∫ x, H (t, x) ∂volume ∂μT) -
          (∫ t, θ t * ∫ x, F₁ (t, x) ∂volume ∂μT) -
            (∫ t, θ t * ∫ x, F₂ (t, x) ∂volume ∂μT) := by
      simp only [integral_neg]
      linarith
    _ = _ := by
      symm
      rw [hTimeSplit]

private theorem cauchyTimeIntegral_pairingIntegrability {d : ℕ}
    (T : ℝ) (_hT : 0 < T) (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (g : ℝ × GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hgTop : MemLp g (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hκuTop : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod volume))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Integrable (fun t => ∫ x, u t x * φ x ∂volume)
        (volume.restrict (Ioo 0 T)) ∧
      Integrable (fun t => ∫ x,
        g (t, x) * φ x - u t x *
          (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) -
            κ x * u t x * φ x ∂volume) (volume.restrict (Ioo 0 T)) ∧
      Integrable (fun t => ∫ x, g (t, x) * φ x ∂volume)
        (volume.restrict (Ioo 0 T)) ∧
      Integrable (fun t => ∫ x, u t x *
        (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume)
        (volume.restrict (Ioo 0 T)) ∧
      Integrable (fun t => ∫ x, κ x * u t x * φ x ∂volume)
        (volume.restrict (Ioo 0 T)) ∧
      (fun t => ∫ x,
        g (t, x) * φ x - u t x *
          (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) -
            κ x * u t x * φ x ∂volume) =ᵐ[volume.restrict (Ioo 0 T)]
        (fun t => (∫ x, g (t, x) * φ x ∂volume) -
          (∫ x, u t x *
            (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume) -
          (∫ x, κ x * u t x * φ x ∂volume)) ∧
      Integrable (fun z : ℝ × GKEK.Phase d => g z * φ z.2)
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      Integrable (fun z : ℝ × GKEK.Phase d => u z.1 z.2 *
        (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ z.2))
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      Integrable (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2 * φ z.2)
        ((volume.restrict (Ioo 0 T)).prod volume) := by
  classical
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μA : Measure (ℝ × GKEK.Phase d) := μT.prod volume
  let O : GKEK.Phase d → ℝ := fun x =>
    -GKEK.phaseLebesgueAdjointFor direction U γ ε φ x
  let E : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * φ z.2
  let F₁ : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * O z.2
  let F₂ : ℝ × GKEK.Phase d → ℝ := fun z => κ z.2 * u z.1 z.2 * φ z.2
  let H : ℝ × GKEK.Phase d → ℝ := fun z => g z * φ z.2
  have hφtop : MemLp φ (⊤ : ℝ≥0∞) volume :=
    hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2 volume
  have hOpData := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε Set.univ isOpen_univ
    (by simpa using hU_lip.locallyLipschitzOn) direction φ hφ (by simp)
  rcases hOpData with ⟨_, hOmeas, _, hOsupport,
    ⟨C, hCnonneg, hOcompactBound⟩⟩
  have hOaeBound : ∀ᵐ x ∂volume, x ∈ tsupport φ → ‖O x‖ ≤ C := by
    filter_upwards [(ae_restrict_iff' hφ.2.measurableSet).mp hOcompactBound]
      with x hxK
    intro hx
    exact (hxK hx).2
  have hObound : ∀ᵐ x ∂volume, ‖O x‖ ≤ C := by
    filter_upwards [hOaeBound] with x hx
    by_cases hxin : x ∈ tsupport φ
    · exact hx hxin
    · have hnot : x ∉ Function.support O := by
        intro hmem
        exact hxin (hOsupport (subset_tsupport O hmem))
      simpa [O, Function.notMem_support.mp hnot] using hCnonneg
  have hOtop : MemLp O (⊤ : ℝ≥0∞) volume :=
    memLp_top_of_bound hOmeas.aestronglyMeasurable C hObound
  have hφsupport : Function.support φ ⊆ tsupport φ := subset_tsupport φ
  have hOsupportFun : Function.support O ⊆ tsupport φ :=
    subset_tsupport O |>.trans hOsupport
  have hK : IsCompact (tsupport φ) := hφ.2
  have hE : Integrable E μA := by
    exact cauchyTimeIntegral_integrableMulPhaseFunction T
      (Function.uncurry u) huTop φ hφtop (tsupport φ) hK hφsupport
  have hF₁ : Integrable F₁ μA := by
    exact cauchyTimeIntegral_integrableMulPhaseFunction T
      (Function.uncurry u) huTop O hOtop (tsupport φ) hK hOsupportFun
  have hF₂ : Integrable F₂ μA := by
    exact cauchyTimeIntegral_integrableMulPhaseFunction T
      (fun z => κ z.2 * u z.1 z.2) hκuTop φ hφtop
      (tsupport φ) hK hφsupport
  have hH : Integrable H μA := by
    exact cauchyTimeIntegral_integrableMulPhaseFunction T g hgTop φ hφtop
      (tsupport φ) hK hφsupport
  have hF : Integrable (fun t => ∫ x, E (t, x) ∂volume) μT := by
    simpa [μA, μT] using hE.integral_prod_left
  have hF₁' : Integrable (fun t => ∫ x, F₁ (t, x) ∂volume) μT := by
    simpa [μA, μT] using hF₁.integral_prod_left
  have hF₂' : Integrable (fun t => ∫ x, F₂ (t, x) ∂volume) μT := by
    simpa [μA, μT] using hF₂.integral_prod_left
  have hH' : Integrable (fun t => ∫ x, H (t, x) ∂volume) μT := by
    simpa [μA, μT] using hH.integral_prod_left
  have hderiv : Integrable (fun t =>
      (∫ x, H (t, x) ∂volume) - (∫ x, F₁ (t, x) ∂volume) -
        (∫ x, F₂ (t, x) ∂volume)) μT :=
    (hH'.sub hF₁').sub hF₂'
  have hsections : ∀ᵐ t ∂μT,
      Integrable (fun x => H (t, x)) volume ∧
      Integrable (fun x => F₁ (t, x)) volume ∧
      Integrable (fun x => F₂ (t, x)) volume := by
    filter_upwards [hH.prod_right_ae, hF₁.prod_right_ae, hF₂.prod_right_ae]
      with t hHt hF₁t hF₂t
    exact ⟨hHt, hF₁t, hF₂t⟩
  have hsectionsEq : (fun t =>
      ∫ x, H (t, x) - F₁ (t, x) - F₂ (t, x) ∂volume) =ᵐ[μT]
      (fun t => ∫ x, H (t, x) ∂volume - ∫ x, F₁ (t, x) ∂volume -
        ∫ x, F₂ (t, x) ∂volume) := by
    filter_upwards [hsections] with t ht
    have hsub : ∫ x, H (t, x) - F₁ (t, x) - F₂ (t, x) ∂volume =
        (∫ x, H (t, x) ∂volume) - ∫ x, F₁ (t, x) ∂volume -
          ∫ x, F₂ (t, x) ∂volume := by
      calc
        _ = (∫ x, H (t, x) - F₁ (t, x) ∂volume) -
            ∫ x, F₂ (t, x) ∂volume := integral_sub (ht.1.sub ht.2.1) ht.2.2
        _ = _ := by rw [integral_sub ht.1 ht.2.1]
    exact hsub
  have hsum := hderiv.congr hsectionsEq.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [E] using hF
  · simpa [H, F₁, F₂, O, μT] using hsum
  · simpa [H, μT] using hH'
  · simpa [F₁, O, μT] using hF₁'
  · simpa [F₂, μT] using hF₂'
  · simpa [H, F₁, F₂, O, μT] using hsectionsEq
  · simpa [H] using hH
  · simpa [F₁, O] using hF₁
  · simpa [F₂] using hF₂

private theorem cauchyTimeIntegral_lpNormSq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f (2 : ℝ≥0∞) μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  · norm_num

private theorem cauchyTimeIntegral_weaklyContinuousL2OnStrip {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : ∀ t, t ∈ Icc 0 T → MemLp (u t) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hcont : ∀ t₀, t₀ ∈ Icc 0 T →
      Tendsto (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε)
        (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u := by
  refine ⟨hu, ?_⟩
  intro v
  let V : ℝ → Lp ℝ (2 : ℝ≥0∞) (GKEK.gibbs U ε) := fun t =>
    if ht : t ∈ Icc 0 T then (hu t ht).toLp (u t) else 0
  have hVcont : ∀ t₀, t₀ ∈ Icc 0 T → ContinuousWithinAt V (Icc 0 T) t₀ := by
    intro t₀ ht₀
    have hroot := (Real.continuous_sqrt.tendsto 0).comp (hcont t₀ ht₀)
    have hnorm : Tendsto (fun t =>
        (eLpNorm (u t - u t₀) (2 : ℝ≥0∞) (GKEK.gibbs U ε)).toReal)
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      have hae : ∀ t, t ∈ Icc 0 T →
          (eLpNorm (u t - u t₀) (2 : ℝ≥0∞) (GKEK.gibbs U ε)).toReal =
            Real.sqrt (∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε) := by
        intro t ht
        exact cauchyTimeIntegral_lpNormSq _ _ ((hu t ht).sub (hu t₀ ht₀))
      have hEq :
          (fun t => (eLpNorm (u t - u t₀) (2 : ℝ≥0∞)
            (GKEK.gibbs U ε)).toReal) =ᶠ[𝓝[Icc 0 T] t₀]
            (fun t => Real.sqrt (∫ x, (u t x - u t₀ x) ^ 2
              ∂GKEK.gibbs U ε)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hae t ht
      have hroot' : Tendsto
          (fun t => Real.sqrt (∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε))
          (𝓝[Icc 0 T] t₀) (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using hroot
      exact Filter.Tendsto.congr' hEq.symm hroot'
    change Tendsto V (𝓝[Icc 0 T] t₀) (𝓝 (V t₀))
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist : ∀ t, t ∈ Icc 0 T → dist (V t) (V t₀) =
        (eLpNorm (u t - u t₀) (2 : ℝ≥0∞) (GKEK.gibbs U ε)).toReal := by
      intro t ht
      simp only [V, dite_eq_left ht, dite_eq_left ht₀, Lp.dist_def]
      have hcoe : (fun x => ((hu t ht).toLp (u t) x -
          (hu t₀ ht₀).toLp (u t₀) x)) =ᵐ[GKEK.gibbs U ε]
          (fun x => u t x - u t₀ x) := by
        filter_upwards [(hu t ht).coeFn_toLp, (hu t₀ ht₀).coeFn_toLp] with x hx hx₀
        rw [hx, hx₀]
      change (eLpNorm (fun x => ((hu t ht).toLp (u t)) x -
        ((hu t₀ ht₀).toLp (u t₀)) x) (2 : ℝ≥0∞) (GKEK.gibbs U ε)).toReal = _
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hcoe)
    apply Filter.Tendsto.congr' ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hdist t ht).symm
  intro t₀ ht₀
  have hinner : ContinuousWithinAt (fun t => inner ℝ v (V t)) (Icc 0 T) t₀ :=
    ContinuousWithinAt.inner continuousWithinAt_const (hVcont t₀ ht₀)
  have hpair : ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      (∫ x, v x * u t x ∂GKEK.gibbs U ε) = inner ℝ v (V t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [V, dite_eq_left ht]
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hu t ht).coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [hx]
    ring
  exact hinner.congr_of_eventuallyEq_of_mem hpair ht₀

set_option linter.style.haveILetI false in
private theorem cauchyTimeIntegral_scalarPairingContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (ε T : ℝ) (hε : 0 < ε)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hu : ∀ t, t ∈ Icc 0 T → MemLp (u t) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hcont : ∀ t₀, t₀ ∈ Icc 0 T →
      Tendsto (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε)
        (𝓝[Icc 0 T] t₀) (𝓝 0))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    ContinuousOn (fun t => ∫ x, u t x * φ x ∂volume) (Icc 0 T) := by
  classical
  have hGibbs : GKEK.gibbs U ε ≤ volume := by
    change volume.withDensity
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) ≤ volume
    calc
      _ ≤ volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [] with x
        apply ENNReal.ofReal_le_one.mpr
        change Real.exp (-GKEK.ham U x / ε) ≤ 1
        rw [Real.exp_le_one_iff]
        have hham : 0 ≤ GKEK.ham U x := by
          rw [GKEK.ham]
          exact add_nonneg (hU_nonneg x.q) (by positivity)
        have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
        rw [neg_div]
        linarith
      _ = volume := withDensity_one
  letI instCauchyTimeIntegralGibbsFiniteOnCompacts :
      IsFiniteMeasureOnCompacts (GKEK.gibbs U ε) :=
    ⟨fun {K} hK => lt_of_le_of_lt (hGibbs K) hK.measure_lt_top⟩
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp
      ((continuous_neg.comp (cauchyTimeIntegral_hamiltonianContinuous U hU_lip)).div_const ε)
  have hρpos : ∀ x, 0 < GKEK.gibbsDensity U ε x := by
    intro x
    exact Real.exp_pos _
  let v : GKEK.Phase d → ℝ := fun x => φ x / GKEK.gibbsDensity U ε x
  have hvcont : Continuous v := by
    dsimp [v]
    exact hφ.1.continuous.div hρcont (fun x => ne_of_gt (hρpos x))
  have hvSupport : Function.support v ⊆ tsupport φ := by
    intro x hx
    by_contra hnot
    have hφzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    simp [v, hφzero]
  have hvcompact : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact hφ.2.isCompact hvSupport
  have hvtop : MemLp v (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hvcont.memLp_top_of_hasCompactSupport hvcompact (GKEK.gibbs U ε)
  have hv2 : MemLp v (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hvcont.memLp_of_hasCompactSupport hvcompact
  have hweakCont := cauchyTimeIntegral_weaklyContinuousL2OnStrip
    U ε T u hu hcont
  let hvLp : Lp ℝ (2 : ℝ≥0∞) (GKEK.gibbs U ε) := hv2.toLp v
  let V : ℝ → ℝ := fun t =>
    ∫ x, hvLp x * u t x ∂GKEK.gibbs U ε
  have hVcont : ContinuousOn V (Icc 0 T) := by
    simpa [V] using hweakCont.2 hvLp
  have hρmeas : Measurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    hρcont.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) < (⊤ : ℝ≥0∞) := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hconvert : ∀ t, t ∈ Icc 0 T →
      V t = ∫ x, u t x * φ x ∂volume := by
    intro t ht
    calc
      V t = ∫ x, v x * u t x ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [hv2.coeFn_toLp] with x hx
        rw [hx]
      _ = ∫ x, (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal *
          (v x * u t x) ∂volume := by
        change (∫ x, v x * u t x ∂volume.withDensity
          (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))) = _
        rw [integral_withDensity_eq_integral_toReal_smul hρmeas hρtop]
        simp only [smul_eq_mul]
      _ = ∫ x, u t x * φ x ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [ENNReal.toReal_ofReal (le_of_lt (hρpos x))]
        change GKEK.gibbsDensity U ε x *
          (φ x / GKEK.gibbsDensity U ε x * u t x) = _
        field_simp [ne_of_gt (hρpos x)]
  apply ContinuousOn.congr hVcont
  intro t ht
  exact (hconvert t ht).symm

private theorem cauchyTimeIntegral_fubiniIcc {d : ℕ} (T a b : ℝ)
    (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ T)
    (F : ℝ × GKEK.Phase d → ℝ)
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod volume)) :
    (∫ x, ∫ t in Icc a b, F (t, x) ∂volume ∂volume) =
      (∫ t in Icc a b, ∫ x, F (t, x) ∂volume ∂volume) := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μI : Measure ℝ := volume.restrict (Icc a b)
  have hIoo : Ioo a b ⊆ Ioo 0 T := by
    intro t ht
    exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hIeq : μI = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hIle : μI ≤ μT := by
    rw [hIeq]
    exact Measure.restrict_mono_set volume hIoo
  have hprodle : μI.prod (volume : Measure (GKEK.Phase d)) ≤
      μT.prod (volume : Measure (GKEK.Phase d)) :=
    Measure.prod_mono (μ := μI) (ν := (volume : Measure (GKEK.Phase d)))
      (μ' := μT) (ν' := (volume : Measure (GKEK.Phase d))) hIle le_rfl
  have hFI : Integrable F (μI.prod volume) := hF.mono_measure hprodle
  calc
    _ = ∫ z, F z ∂(μI.prod volume) := by
      simpa [μI] using (integral_prod_symm F hFI).symm
    _ = _ := by
      simpa [μI] using (integral_prod F hFI)

private theorem cauchyTimeIntegral_integrableMulLocalPhaseTest {d : ℕ}
    (f φ : GKEK.Phase d → ℝ)
    (hfloc : LocallyIntegrableOn f Set.univ volume)
    (hφ : GKEK.IsPhaseTest φ) : Integrable (fun x => f x * φ x) volume := by
  let K := tsupport φ
  have hK : IsCompact K := hφ.2
  have hfloc' := (locallyIntegrableOn_iff isOpen_univ.isLocallyClosed).mp hfloc
  have hfK : IntegrableOn f K volume := hfloc' K (by simp [K]) hK
  obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  have hφbound : ∀ᵐ x ∂(volume.restrict K), ‖φ x‖ ≤ C := by
    filter_upwards [] with x
    exact hC x
  have hfφK : IntegrableOn (fun x => f x * φ x) K volume := by
    simpa [IntegrableOn, smul_eq_mul, mul_comm] using
      hfK.bdd_mul hφ.1.continuous.aestronglyMeasurable hφbound
  have hsupp : Function.support (fun x => f x * φ x) ⊆ K := by
    intro x hx
    have hφx : φ x ≠ 0 := by
      intro hzero
      exact (Function.mem_support.mp hx) (by simp [hzero])
    exact subset_tsupport φ hφx
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hfφK

private theorem cauchyTimeIntegral_intervalTestEquation {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (f : GKEK.Phase d → ℝ)
    (g : ℝ × GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution direction U γ ε T
      f g κ u)
    (huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hgTop : MemLp g (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hκuTop : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod volume))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (W : GKEK.Phase d → ℝ)
    (hW : ∀ x, W x = ∫ t in Icc a b, u t x ∂volume)
    (hgavgli : LocallyIntegrableOn
      (fun x => ∫ t in Icc a b, g (t, x) ∂volume) Set.univ volume)
    (hκWli : LocallyIntegrableOn (fun x => κ x * W x) Set.univ volume)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    ∫ x, W x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume =
      ∫ x, (u a x - u b x + (∫ t in Icc a b, g (t, x) ∂volume) -
        κ x * W x) * φ x ∂volume := by
  let O : GKEK.Phase d → ℝ := fun x =>
    -GKEK.phaseLebesgueAdjointFor direction U γ ε φ x
  let F : ℝ → ℝ := fun t => ∫ x, u t x * φ x ∂volume
  let F' : ℝ → ℝ := fun t => ∫ x,
    g (t, x) * φ x - u t x * O x - κ x * u t x * φ x ∂volume
  let Hbar : ℝ → ℝ := fun t => ∫ x, g (t, x) * φ x ∂volume
  let Obar : ℝ → ℝ := fun t => ∫ x, u t x * O x ∂volume
  let Kbar : ℝ → ℝ := fun t => ∫ x, κ x * u t x * φ x ∂volume
  rcases cauchyTimeIntegral_pairingIntegrability T hT direction U hU_lip
      γ ε hγ hε g κ u huTop hgTop hκuTop φ hφ with
    ⟨hFInt, hF'Int, hHInt, hOInt, hKInt, hSplitAE,
      hHprod, hOprod, hKprod⟩
  have hFcont0 := cauchyTimeIntegral_scalarPairingContinuous U hU_lip
    hU_nonneg ε T hε u hsol.slice_L2 hsol.cont_L2 φ hφ
  have hstrip : Icc a b ⊆ Icc 0 T := by
    intro t ht
    exact ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
  have hFcont : ContinuousOn F (Icc a b) := by
    simpa [F] using hFcont0.mono hstrip
  let μI : Measure ℝ := volume.restrict (Icc a b)
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  have hIeq : μI = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hIopen : Ioo a b ⊆ Ioo 0 T := by
    intro t ht
    exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hIle : μI ≤ μT := by
    rw [hIeq]
    exact Measure.restrict_mono_set volume hIopen
  have hFIntI : Integrable F μI := by
    exact hFInt.mono_measure hIle
  have hF'IntI : Integrable F' μI := by
    exact hF'Int.mono_measure hIle
  have hFIntOpen : Integrable F (volume.restrict (Ioo a b)) := by
    rw [← hIeq]
    exact hFIntI
  have hFIntOn : IntegrableOn F (Ioo a b) volume := by
    simpa [IntegrableOn] using hFIntOpen
  have hFloc : LocallyIntegrableOn F (Ioo a b) volume :=
    hFIntOn.locallyIntegrableOn
  have hF'IntOpen : Integrable F' (volume.restrict (Ioo a b)) := by
    rw [← hIeq]
    exact hF'IntI
  have hF'On : IntegrableOn F' (Ioo a b) volume := by
    simpa [IntegrableOn] using hF'IntOpen
  have hidentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a b →
      ∫ t in Ioo a b, -(deriv θ t * F t) ∂volume =
        ∫ t in Ioo a b, θ t * F' t ∂volume := by
    intro θ hθ hθc hθsupp
    have hθstrip : tsupport θ ⊆ Ioo 0 T := by
      intro t ht
      exact ⟨lt_of_le_of_lt ha (hθsupp ht).1,
        lt_of_lt_of_le (hθsupp ht).2 hb⟩
    have hsep := cauchyTimeIntegral_separatedTestIdentity T hT direction U hU_lip
      γ ε hγ hε f g κ u
      (cauchyTimeIntegral_ordinaryWeakForm direction U hU_lip hU_nonneg
        γ ε T hγ hε hT f g κ u hsol)
      huTop hgTop hκuTop φ hφ θ hθ hθc hθstrip
    have hleftSupport : tsupport (fun t => deriv θ t * F t) ⊆ Ioo a b :=
      tsupport_mul_subset_left.trans (tsupport_deriv_subset.trans hθsupp)
    have hleftNegSupport : tsupport (fun t => -(deriv θ t * F t)) ⊆ Ioo a b := by
      simpa using hleftSupport
    have hleftNegStrip : tsupport (fun t => -(deriv θ t * F t)) ⊆ Ioo 0 T := by
      simpa using (tsupport_mul_subset_left.trans
        (tsupport_deriv_subset.trans hθstrip))
    have hrightSupport : tsupport (fun t => θ t * F' t) ⊆ Ioo a b :=
      tsupport_mul_subset_left.trans hθsupp
    have hleftLarge : ∫ t in Ioo 0 T, -(deriv θ t * F t) ∂volume =
        ∫ t in Ioo a b, -(deriv θ t * F t) ∂volume := by
      calc
        _ = ∫ t, -(deriv θ t * F t) ∂volume :=
          (cauchyTimeIntegral_integralEqOfTSupportSubset measurableSet_Ioo
            hleftNegStrip).symm
        _ = ∫ t in Ioo a b, -(deriv θ t * F t) ∂volume :=
          cauchyTimeIntegral_integralEqOfTSupportSubset measurableSet_Ioo hleftNegSupport
    have hrightLarge : ∫ t in Ioo 0 T, θ t * F' t ∂volume =
        ∫ t in Ioo a b, θ t * F' t ∂volume := by
      calc
        _ = ∫ t, θ t * F' t ∂volume :=
          (cauchyTimeIntegral_integralEqOfTSupportSubset measurableSet_Ioo
            (tsupport_mul_subset_left.trans hθstrip)).symm
        _ = _ := cauchyTimeIntegral_integralEqOfTSupportSubset
          measurableSet_Ioo hrightSupport
    exact hleftLarge.symm.trans (hsep.trans hrightLarge)
  have hFTC := cauchyTimeIntegral_weakIntervalEndpoint hab F F' hFcont
    hFloc hF'On hidentity
  have hSplitI : (∫ t, F' t ∂μI) =
      (∫ t, Hbar t ∂μI) - (∫ t, Obar t ∂μI) - (∫ t, Kbar t ∂μI) := by
    have hSplitAEI : F' =ᵐ[μI] (fun t => (Hbar t - Obar t) - Kbar t) :=
      hSplitAE.filter_mono (ae_mono hIle)
    calc
      _ = ∫ t, (Hbar t - Obar t) - Kbar t ∂μI :=
        integral_congr_ae hSplitAEI
      _ = (∫ t, Hbar t - Obar t ∂μI) - (∫ t, Kbar t ∂μI) :=
        integral_sub ((hHInt.mono_measure hIle).sub (hOInt.mono_measure hIle))
          (hKInt.mono_measure hIle)
      _ = _ := by
        rw [integral_sub (hHInt.mono_measure hIle) (hOInt.mono_measure hIle)]
  have hscalar : (∫ t, Obar t ∂μI) =
      F a - F b + (∫ t, Hbar t ∂μI) - (∫ t, Kbar t ∂μI) := by
    have hFTC' : F b - F a = ∫ t, F' t ∂μI := by
      simpa [μI, integral_Icc_eq_integral_Ioo] using hFTC
    rw [hSplitI] at hFTC'
    linarith
  have hHprodI : Integrable (fun z : ℝ × GKEK.Phase d => g z * φ z.2)
      (μI.prod volume) := by
    have hle : μI.prod (volume : Measure (GKEK.Phase d)) ≤
        μT.prod (volume : Measure (GKEK.Phase d)) := by
      exact Measure.prod_mono (μ := μI) (ν := (volume : Measure (GKEK.Phase d)))
        (μ' := μT) (ν' := (volume : Measure (GKEK.Phase d))) hIle le_rfl
    exact hHprod.mono_measure hle
  have hOprodI : Integrable (fun z : ℝ × GKEK.Phase d => u z.1 z.2 * O z.2)
      (μI.prod volume) := by
    have hle : μI.prod (volume : Measure (GKEK.Phase d)) ≤
        μT.prod (volume : Measure (GKEK.Phase d)) := by
      exact Measure.prod_mono (μ := μI) (ν := (volume : Measure (GKEK.Phase d)))
        (μ' := μT) (ν' := (volume : Measure (GKEK.Phase d))) hIle le_rfl
    exact hOprod.mono_measure hle
  have hKprodI : Integrable (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2 * φ z.2)
      (μI.prod volume) := by
    have hle : μI.prod (volume : Measure (GKEK.Phase d)) ≤
        μT.prod (volume : Measure (GKEK.Phase d)) := by
      exact Measure.prod_mono (μ := μI) (ν := (volume : Measure (GKEK.Phase d)))
        (μ' := μT) (ν' := (volume : Measure (GKEK.Phase d))) hIle le_rfl
    exact hKprod.mono_measure hle
  have hFubH := cauchyTimeIntegral_fubiniIcc T a b ha hab hb
    (fun z : ℝ × GKEK.Phase d => g z * φ z.2) hHprod
  have hFubO := cauchyTimeIntegral_fubiniIcc T a b ha hab hb
    (fun z : ℝ × GKEK.Phase d => u z.1 z.2 * O z.2) hOprod
  have hFubK := cauchyTimeIntegral_fubiniIcc T a b ha hab hb
    (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2 * φ z.2) hKprod
  have hLHS : (∫ x, W x * O x ∂volume) = ∫ t, Obar t ∂μI := by
    calc
      _ = ∫ x, ∫ t in Icc a b, u t x * O x ∂volume ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [hW x, integral_mul_const]
      _ = ∫ t, Obar t ∂μI := by
        simpa [μI, Obar, O] using hFubO
  have hGavg : (∫ x, (∫ t in Icc a b, g (t, x) ∂volume) * φ x ∂volume) =
      ∫ t, Hbar t ∂μI := by
    calc
      _ = ∫ x, ∫ t in Icc a b, g (t, x) * φ x ∂volume ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [integral_mul_const]
      _ = ∫ t, Hbar t ∂μI := by
        simpa [μI, Hbar] using hFubH
  have hAbs : (∫ x, κ x * W x * φ x ∂volume) = ∫ t, Kbar t ∂μI := by
    calc
      _ = ∫ x, ∫ t in Icc a b, κ x * u t x * φ x ∂volume ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        calc
          κ x * W x * φ x = κ x * (∫ t in Icc a b, u t x ∂volume) * φ x := by
            rw [hW x]
          _ =
              (κ x * φ x) * (∫ t in Icc a b, u t x ∂volume) := by ring
          _ = ∫ t in Icc a b, (κ x * φ x) * u t x ∂volume :=
            (integral_const_mul _ _).symm
          _ = ∫ t in Icc a b, κ x * u t x * φ x ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with t
            ring
      _ = ∫ t, Kbar t ∂μI := by
        simpa [μI, Kbar] using hFubK
  have hU1 := cauchyTimeIntegral_integrableMulLocalPhaseTest (u a) φ
    (cauchyTimeIntegral_sliceLocallyIntegrable U ε hε hU_lip (u a) <|
      hsol.slice_L2 a ⟨ha, le_trans (le_of_lt hab) hb⟩) hφ
  have hU2 := cauchyTimeIntegral_integrableMulLocalPhaseTest (u b) φ
    (cauchyTimeIntegral_sliceLocallyIntegrable U ε hε hU_lip (u b) <|
      hsol.slice_L2 b ⟨le_of_lt (lt_of_le_of_lt ha hab), hb⟩) hφ
  have hG : Integrable
      (fun x => (∫ t in Icc a b, g (t, x) ∂volume) * φ x) volume :=
    cauchyTimeIntegral_integrableMulLocalPhaseTest _ φ hgavgli hφ
  have hAbsInt : Integrable (fun x => κ x * W x * φ x) volume := by
    have hkwφ := cauchyTimeIntegral_integrableMulLocalPhaseTest
      (fun x => κ x * W x) φ hκWli hφ
    simpa [mul_assoc] using hkwφ
  have hDiff : Integrable (fun x => (u a x - u b x) * φ x) volume := by
    refine (hU1.sub hU2).congr ?_
    filter_upwards [] with x
    simp only [Pi.sub_apply]
    ring
  have hSum : Integrable
      (fun x => (u a x - u b x) * φ x +
        (∫ t in Icc a b, g (t, x) ∂volume) * φ x) volume := hDiff.add hG
  have hRHS : (∫ x,
      (u a x - u b x + (∫ t in Icc a b, g (t, x) ∂volume) -
        κ x * W x) * φ x ∂volume) =
      F a - F b + (∫ t, Hbar t ∂μI) - (∫ t, Kbar t ∂μI) := by
    calc
      _ = (∫ x, (u a x - u b x) * φ x ∂volume) +
          (∫ x, (∫ t in Icc a b, g (t, x) ∂volume) * φ x ∂volume) -
            (∫ x, κ x * W x * φ x ∂volume) := by
        have hpoint : (fun x =>
            (u a x - u b x + (∫ t in Icc a b, g (t, x) ∂volume) -
              κ x * W x) * φ x) =ᵐ[volume] (fun x =>
            (u a x - u b x) * φ x +
              (∫ t in Icc a b, g (t, x) ∂volume) * φ x -
                κ x * W x * φ x) := by
          filter_upwards [] with x
          ring
        rw [integral_congr_ae hpoint, integral_sub hSum hAbsInt,
          integral_add hDiff hG]
      _ = _ := by
        have hDiffEq :
            (∫ x, (u a x - u b x) * φ x ∂volume) =
              (∫ x, u a x * φ x ∂volume) - (∫ x, u b x * φ x ∂volume) := by
          calc
            _ = ∫ x, u a x * φ x - u b x * φ x ∂volume := by
              apply integral_congr_ae
              filter_upwards [] with x
              ring
            _ = _ := integral_sub hU1 hU2
        rw [hDiffEq, hGavg, hAbs]
  calc
    _ = ∫ t, Obar t ∂μI := hLHS
    _ = _ := hscalar.trans hRHS.symm

private theorem cauchyTimeIntegral_intervalWeakEquation {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (W : GKEK.Phase d → ℝ)
    (hW : ∀ x, W x = ∫ t in Icc a b, u t x ∂volume) :
    GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε W
      (fun x => u a x - u b x +
        (∫ t in Icc a b, g (t, x) ∂volume) - κ x * W x) := by
  rcases cauchyTimeIntegral_openLebesgueBounds direction U γ ε T hT
      f g κ u hsol with ⟨huTop, hgTop, _, hκuTop⟩
  rcases cauchyTimeIntegral_intervalLocalIntegrability direction U γ ε T hT
      f g κ u hsol a b ha hb W hW with ⟨hWli, ⟨hgavgli, hκWli⟩⟩
  have hUaLI : LocallyIntegrableOn (u a) Set.univ volume :=
    cauchyTimeIntegral_sliceLocallyIntegrable U ε hε hU_lip (u a)
      (hsol.slice_L2 a ⟨ha, le_trans (le_of_lt hab) hb⟩)
  have hUbLI : LocallyIntegrableOn (u b) Set.univ volume :=
    cauchyTimeIntegral_sliceLocallyIntegrable U ε hε hU_lip (u b)
      (hsol.slice_L2 b ⟨le_of_lt (lt_of_le_of_lt ha hab), hb⟩)
  have hRhsLI : LocallyIntegrableOn
      (fun x => u a x - u b x + (∫ t in Icc a b, g (t, x) ∂volume) - κ x * W x)
      Set.univ volume := by
    exact ((hUaLI.sub hUbLI).add hgavgli).sub hκWli
  refine ⟨isOpen_univ, hWli, hRhsLI, ?_⟩
  intro φ hφ hφsupport
  have htest := cauchyTimeIntegral_intervalTestEquation direction U hU_lip
    hU_nonneg γ ε T hγ hε hT f g κ u hsol huTop hgTop hκuTop
    a b ha hab hb W hW hgavgli hκWli φ hφ
  simpa using htest

private theorem cauchyTimeIntegral_phaseMomentumPartialTest {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest (GKEK.phaseMomentumPartial φ i) ∧
      tsupport (GKEK.phaseMomentumPartial φ i) ⊆ tsupport φ := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    φ hφ1
  have hcoord (x : GKEK.Phase d) :
      GKEK.phaseMomentumPartial φ i x =
        (GKEK.gradP (fun z => φ z.2) (0, x)) i := by
    change fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
        (EuclideanSpace.single i 1) =
      (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i
    have hinner : inner ℝ (EuclideanSpace.single i 1)
        (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) =
        fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := by
      rw [real_inner_comm]
      exact inner_gradient_left
    calc
      _ = inner ℝ (EuclideanSpace.single i 1)
          (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) := hinner.symm
      _ = _ := by rw [EuclideanSpace.inner_single_left]; simp
  have hEq : GKEK.phaseMomentumPartial φ i = fun x =>
      fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext x
    calc
      _ = (GKEK.gradP (fun z => φ z.2) (0, x)) i := hcoord x
      _ = inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => φ z.2) (0, x)) := by
        rw [EuclideanSpace.inner_single_left]
        simp
      _ = _ := by
        have hsplit' := hsplit x 0 (EuclideanSpace.single i 1)
        simp only [inner_zero_left, zero_add] at hsplit'
        exact hsplit'.symm
  refine ⟨?_, ?_⟩
  · constructor
    · rw [hEq]
      exact (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · rw [hEq]
      exact HasCompactSupport.fderiv_apply ℝ hφ.2 _
  · rw [hEq]
    exact tsupport_fderiv_apply_subset ℝ _

private theorem cauchyTimeIntegral_spacetimeMomentumPartialFactor {d : ℕ}
    (θ : ℝ → ℝ) (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i : Fin d) (t : ℝ) (x : GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial (fun z => θ z.1 * φ z.2) i (t, x) =
      θ t * GKEK.phaseMomentumPartial φ i x := by
  have hslice : DifferentiableAt ℝ
      (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p := by
    exact ((hφ.comp (by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp)).differentiableAt
  change fderiv ℝ (fun p : GKEK.Pos d =>
      θ t * φ (GKEK.Phase.mk x.q p)) x.p (EuclideanSpace.single i 1) = _
  rw [fderiv_const_mul hslice]
  simp [GKEK.phaseMomentumPartial, smul_eq_mul]

set_option linter.style.haveILetI false in
private theorem cauchyTimeIntegral_integrableGradientTestProduct {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hU_lip : LocallyLipschitz U)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    Integrable (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  rcases cauchyTimeIntegral_phaseMomentumPartialTest φ hφ i with ⟨_, _⟩
  let K := tsupport φ
  have hK : IsCompact K := hφ.2
  obtain ⟨c, hc, hvol⟩ :=
    cauchyTimeIntegral_volumeLeGibbsOnCompact U ε hε hU_lip K hK
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let νK : Measure (GKEK.Phase d) := volume.restrict K
  letI instCauchyTimeIntegralGradientGibbsSFinite :
      SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hprodle : μt.prod νK ≤ c • (μt.prod (GKEK.gibbs U ε)) := by
    calc
      _ ≤ μt.prod (c • GKEK.gibbs U ε) := Measure.prod_mono le_rfl hvol
      _ = c • (μt.prod (GKEK.gibbs U ε)) := Measure.prod_smul_right c
  have hGK : MemLp G (2 : ℝ≥0∞) (μt.prod νK) :=
    hG.of_measure_le_smul hc hprodle
  have hGKi : MemLp (fun z : ℝ × GKEK.Phase d => G z i)
      (2 : ℝ≥0∞) (μt.prod νK) := by
    change MemLp (fun z => (EuclideanSpace.proj (𝕜 := ℝ) i) (G z))
      (2 : ℝ≥0∞) (μt.prod νK)
    exact hGK.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hφtop : MemLp φ (⊤ : ℝ≥0∞) volume :=
    hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2 volume
  letI instCauchyTimeIntegralFiniteK : IsFiniteMeasure νK :=
    ⟨by simpa [νK] using hK.measure_lt_top⟩
  have hφKtop : MemLp φ (⊤ : ℝ≥0∞) νK := hφtop.mono_measure Measure.restrict_le_self
  have hφK : MemLp φ (2 : ℝ≥0∞) νK := hφKtop.mono_exponent (by norm_num)
  have hφLift : MemLp (fun z : ℝ × GKEK.Phase d => φ z.2)
      (2 : ℝ≥0∞) (μt.prod νK) := by
    exact hφK.comp_snd μt
  have hprodLp : MemLp (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      (1 : ℝ≥0∞) (μt.prod νK) :=
    MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hGKi hφLift
  have hprodInt : Integrable (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      (μt.prod νK) := memLp_one_iff_integrable.mp hprodLp
  have hrestrict : μt.prod νK = (μt.prod volume).restrict (Set.univ ×ˢ K) := by
    simpa [νK] using (Measure.prod_restrict (μ := μt) (ν := volume)
      (Set.univ : Set ℝ) K)
  have hOn : IntegrableOn (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      (Set.univ ×ˢ K) (μt.prod volume) := by
    change Integrable (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      ((μt.prod volume).restrict (Set.univ ×ˢ K))
    rw [← hrestrict]
    exact hprodInt
  have hsupport : Function.support (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      ⊆ Set.univ ×ˢ K := by
    rintro ⟨t, x⟩ hx
    have hφx : φ x ≠ 0 := by
      intro hzero
      exact (Function.mem_support.mp hx) (by simp [hzero])
    exact ⟨Set.mem_univ _, subset_tsupport φ hφx⟩
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hOn

/-- The time average of a spacetime `L²` gradient belongs to the phase-space `L²` space and
obeys the integrated Cauchy--Schwarz estimate. The time interval may meet either endpoint of
the ambient strip; its endpoints do not affect the integrals. -/
private theorem cauchyTimeIntegral_averageGradient {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure (GKEK.Phase d)) [SFinite ν]
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (G : ℝ × GKEK.Phase d → E)
    (hG : MemLp G (2 : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod ν)) :
    ∃ H : GKEK.Phase d → E,
      MemLp H (2 : ℝ≥0∞) ν ∧
      H =ᵐ[ν] (fun x => ∫ t in Icc a b, G (t, x) ∂volume) ∧
      (∫ x, ‖H x‖ ^ 2 ∂ν) ≤
        (b - a) * (∫ t in Icc a b, ∫ x, ‖G (t, x)‖ ^ 2 ∂ν ∂volume) := by
  let μt : Measure ℝ := volume.restrict (Ioo a b)
  have habs : Ioo a b ⊆ Ioo 0 T := by
    intro t ht
    exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hμle : μt ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono_set volume habs
  have hprodle : μt.prod ν ≤ (volume.restrict (Ioo 0 T)).prod ν :=
    Measure.prod_mono hμle le_rfl
  have hGsm : AEStronglyMeasurable G (μt.prod ν) :=
    hG.aestronglyMeasurable.mono_measure hprodle
  have hGsq0 : Integrable (fun z => ‖G z‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod ν) := by
    simpa using hG.integrable_norm_rpow (by norm_num) (by norm_num)
  have hGsq : Integrable (fun z => ‖G z‖ ^ 2) (μt.prod ν) :=
    hGsq0.mono_measure hprodle
  let H : GKEK.Phase d → E := fun x => ∫ t, G (t, x) ∂μt
  have hHsm : AEStronglyMeasurable H ν := by
    simpa [H] using hGsm.prod_swap.integral_prod_right'
  have hHsqMajor : Integrable (fun x => ∫ t, ‖G (t, x)‖ ^ 2 ∂μt) ν :=
    hGsq.swap.integral_prod_left
  have hsections : ∀ᵐ x ∂ν,
      AEStronglyMeasurable (fun t => G (t, x)) μt ∧
      Integrable (fun t => ‖G (t, x)‖ ^ 2) μt := by
    filter_upwards [hGsm.prod_swap.prodMk_left, hGsq.prod_left_ae] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hpoint : ∀ᵐ x ∂ν,
      ‖H x‖ ^ 2 ≤ (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt := by
    filter_upwards [hsections] with x hx
    let _inst : IsFiniteMeasure μt := ⟨by simp [μt]⟩
    have hsec : MemLp (fun t => G (t, x)) (2 : ℝ≥0∞) μt :=
      (memLp_two_iff_integrable_sq_norm hx.1).2 hx.2
    have hsecInt : Integrable (fun t => G (t, x)) μt := hsec.integrable (by norm_num)
    have hnorm_le : ‖∫ t, G (t, x) ∂μt‖ ≤ ∫ t, ‖G (t, x)‖ ∂μt :=
      norm_integral_le_integral_norm _
    have hcs : ∫ t, ‖G (t, x)‖ * 1 ∂μt ≤
        (∫ t, ‖G (t, x)‖ ^ (2 : ℝ) ∂μt) ^ (1 / 2 : ℝ) *
          (∫ t, (1 : ℝ) ^ (2 : ℝ) ∂μt) ^ (1 / 2 : ℝ) := by
      apply integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (by
        rw [Real.holderConjugate_iff]
        norm_num)
      · exact ae_of_all _ (fun _ => norm_nonneg _)
      · exact ae_of_all _ (fun _ => zero_le_one)
      · simpa using hsec.norm
      · exact memLp_const (1 : ℝ)
    have hI_nonneg : 0 ≤ ∫ t, ‖G (t, x)‖ ^ 2 ∂μt :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hmeasure : μt.real Set.univ = b - a := by
      simp [μt, hab.le]
    have hL : ∫ t, (1 : ℝ) ^ 2 ∂μt = b - a := by
      simp [hmeasure]
    have hL_nonneg : 0 ≤ b - a := le_of_lt (sub_pos.mpr hab)
    have hcs' : (∫ t, ‖G (t, x)‖ ∂μt) ≤
        (∫ t, ‖G (t, x)‖ ^ 2 ∂μt) ^ (1 / 2 : ℝ) *
          (b - a) ^ (1 / 2 : ℝ) := by
      simpa [integral_mul_const, Real.rpow_natCast, hmeasure] using hcs
    calc
      ‖H x‖ ^ 2 ≤
          ((∫ t, ‖G (t, x)‖ ^ 2 ∂μt) ^ (1 / 2 : ℝ) *
            (b - a) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        exact hnorm_le.trans hcs'
      _ = (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hI_nonneg,
          ← Real.sqrt_eq_rpow, Real.sq_sqrt hL_nonneg]
        ring
  have hMajor : Integrable
      (fun x => (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt) ν :=
    hHsqMajor.const_mul (b - a)
  have hHsqMeas : AEStronglyMeasurable (fun x => ‖H x‖ ^ 2) ν :=
    (hHsm.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
  have hHsq : Integrable (fun x => ‖H x‖ ^ 2) ν :=
    hMajor.mono' hHsqMeas <| hpoint.mono fun x hx => by
    have hR : 0 ≤ (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt :=
      mul_nonneg (sub_nonneg.mpr hab.le) (integral_nonneg (fun _ => sq_nonneg _))
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖H x‖)),
      abs_of_nonneg hR] using hx
  have hFubini :
      (∫ x, ∫ t, ‖G (t, x)‖ ^ 2 ∂μt ∂ν) =
        ∫ t, ∫ x, ‖G (t, x)‖ ^ 2 ∂ν ∂μt := by
    calc
      _ = ∫ z, ‖G z‖ ^ 2 ∂(μt.prod ν) := (integral_prod_symm _ hGsq).symm
      _ = _ := integral_prod _ hGsq
  have hbound : (∫ x, ‖H x‖ ^ 2 ∂ν) ≤
      (b - a) * (∫ t, ∫ x, ‖G (t, x)‖ ^ 2 ∂ν ∂μt) := by
    calc
      (∫ x, ‖H x‖ ^ 2 ∂ν) ≤
          ∫ x, (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt ∂ν :=
        integral_mono_ae hHsq hMajor hpoint
      _ = (b - a) * ∫ x, ∫ t, ‖G (t, x)‖ ^ 2 ∂μt ∂ν :=
        integral_const_mul _ _
      _ = _ := congrArg ((b - a) * ·) hFubini
  have hEq : H =ᵐ[ν] (fun x => ∫ t in Icc a b, G (t, x) ∂volume) := by
    filter_upwards [] with x
    simp [H, μt, integral_Icc_eq_integral_Ioo]
  refine ⟨H, (memLp_two_iff_integrable_sq_norm hHsm).2 hHsq, hEq, ?_⟩
  simpa [μt, integral_Icc_eq_integral_Ioo] using hbound

set_option linter.style.haveILetI false in
private theorem cauchyTimeIntegral_timeAverageLocallyMemLp {d : ℕ}
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (u : ℝ → GKEK.Phase d → ℝ)
    (huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (W : GKEK.Phase d → ℝ)
    (hW : ∀ x, W x = ∫ t in Icc a b, u t x ∂volume) :
    GKEK.LocallyMemLpOn volume Set.univ W := by
  intro K hK _
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let νK : Measure (GKEK.Phase d) := volume.restrict K
  have hprodle : μT.prod νK ≤
      μT.prod volume := by
    dsimp [μT]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hUtopK : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) (μT.prod νK) :=
    huTop.mono_measure hprodle
  letI instCauchyTimeIntegralAverageTimeFinite : IsFiniteMeasure μT :=
    ⟨by simp [μT]⟩
  letI instCauchyTimeIntegralAverageSpaceFinite : IsFiniteMeasure νK :=
    ⟨by simpa [νK] using hK.measure_lt_top⟩
  letI instCauchyTimeIntegralAverageProductFinite : IsFiniteMeasure (μT.prod νK) := by
    dsimp [μT, νK]
    infer_instance
  have hUtwoK : MemLp (Function.uncurry u) (2 : ℝ≥0∞) (μT.prod νK) :=
    hUtopK.mono_exponent (by norm_num)
  letI instCauchyTimeIntegralAverageSpaceSFinite : SFinite νK := by
    infer_instance
  obtain ⟨H, hH, hHeq, _⟩ := cauchyTimeIntegral_averageGradient
    νK T a b ha hab hb (Function.uncurry u) hUtwoK
  have hHW : H =ᵐ[νK] W := by
    filter_upwards [hHeq] with x hx
    calc
      H x = ∫ t in Icc a b, u t x ∂volume := hx
      _ = W x := (hW x).symm
  exact (memLp_congr_ae hHW).1 hH

set_option linter.style.haveILetI false in
private theorem cauchyTimeIntegral_averageGradientHasWeakMomentum {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε T a b : ℝ) (hε : 0 < ε) (_hT : 0 < T)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (u : ℝ → GKEK.Phase d → ℝ)
    (huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (W : GKEK.Phase d → ℝ)
    (hW : ∀ x, W x = ∫ t in Icc a b, u t x ∂volume)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hGweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry u) G) :
    ∃ G_W : GKEK.Phase d → GKEK.Pos d,
      MemLp G_W (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      GKEK.HasWeakMomentumGradientOn Set.univ W G_W ∧
      G_W =ᵐ[GKEK.gibbs U ε]
        (fun x => ∫ t in Icc a b, G (t, x) ∂volume) ∧
      (∫ x, ‖G_W x‖ ^ 2 ∂GKEK.gibbs U ε) ≤
        (b - a) * (∫ t in Icc a b,
          ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) := by
  let ν : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μA : Measure (ℝ × GKEK.Phase d) := μT.prod volume
  letI instCauchyTimeIntegralAverageGibbsSFinite : SFinite ν := by
    dsimp [ν, GKEK.gibbs]
    infer_instance
  rcases cauchyTimeIntegral_averageGradient ν T a b ha hab hb G hG with
    ⟨G_W, hGWmem, hGWavg, hGWbound⟩
  have hVolAC : volume ≪ ν := cauchyTimeIntegral_volumeAbsolutelyContinuousGibbs U ε hU_lip
  have hGWasmeas : AEStronglyMeasurable G_W volume :=
    hGWmem.aestronglyMeasurable.mono_ac hVolAC
  have hWloc : GKEK.LocallyMemLpOn volume Set.univ W :=
    cauchyTimeIntegral_timeAverageLocallyMemLp T a b ha hab hb u huTop W hW
  have hGWloc : GKEK.LocallyMemLpOn volume Set.univ G_W :=
    cauchyTimeIntegral_locallyMemLpGibbs U ε hε hU_lip G_W hGWmem
  have hGweak' := hGweak.2.2.2.2
  have hGWasmeasUniv : AEStronglyMeasurable G_W (volume.restrict Set.univ) := by
    simpa [Measure.restrict_univ] using hGWasmeas
  refine ⟨G_W, hGWmem, ⟨isOpen_univ, hGWasmeasUniv, hWloc, hGWloc, ?_⟩,
    hGWavg, hGWbound⟩
  intro φ hφ hφsupport i
  rcases cauchyTimeIntegral_phaseMomentumPartialTest φ hφ i with
    ⟨hPtest, hPsupport⟩
  let P : GKEK.Phase d → ℝ := GKEK.phaseMomentumPartial φ i
  let Afun : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * P z.2
  let Bfun : ℝ × GKEK.Phase d → ℝ := fun z => G z i * φ z.2
  let At : ℝ → ℝ := fun t => ∫ x, u t x * P x ∂volume
  let Bt : ℝ → ℝ := fun t => ∫ x, G (t, x) i * φ x ∂volume
  let S : ℝ → ℝ := fun t => At t + Bt t
  have hPtop : MemLp P (⊤ : ℝ≥0∞) volume := by
    simpa [P] using hPtest.1.continuous.memLp_top_of_hasCompactSupport hPtest.2 volume
  have hPsupportFun : Function.support P ⊆ tsupport φ :=
    subset_tsupport P |>.trans hPsupport
  have hAprod : Integrable Afun μA := by
    exact cauchyTimeIntegral_integrableMulPhaseFunction T (Function.uncurry u)
      huTop P hPtop (tsupport φ) hφ.2 hPsupportFun
  have hBprod : Integrable Bfun μA :=
    cauchyTimeIntegral_integrableGradientTestProduct U ε T hε hU_lip G hG φ hφ i
  have hAt : Integrable At μT := by
    simpa [At, Afun, μA, μT] using hAprod.integral_prod_left
  have hBt : Integrable Bt μT := by
    simpa [Bt, Bfun, μA, μT] using hBprod.integral_prod_left
  have hSt : Integrable S μT := by
    exact hAt.add hBt
  have htestIdentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo 0 T → ∫ t, θ t * S t ∂volume = 0 := by
    intro θ hθ hθcompact hθsupport
    let ψ : ℝ × GKEK.Phase d → ℝ := fun z => θ z.1 * φ z.2
    have hψcd : ContDiff ℝ ∞ ψ := by
      dsimp [ψ]
      exact (hθ.comp contDiff_fst).mul (hφ.1.comp contDiff_snd)
    have hψsupport : Function.support ψ ⊆ tsupport θ ×ˢ tsupport φ := by
      intro z hz
      have hzts : z ∈ tsupport ψ := subset_tsupport ψ hz
      constructor
      · have hleft : z ∈ tsupport (fun y : ℝ × GKEK.Phase d => θ y.1) := by
          simpa [ψ] using tsupport_mul_subset_left hzts
        exact tsupport_comp_subset_preimage θ continuous_fst hleft
      · have hright : z ∈ tsupport (fun y : ℝ × GKEK.Phase d => φ y.2) := by
          simpa [ψ] using tsupport_mul_subset_right hzts
        exact tsupport_comp_subset_preimage φ continuous_snd hright
    have hψcompact : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (hθcompact.prod hφ.2) hψsupport
    have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := ⟨hψcd, hψcompact⟩
    have hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      intro z hz
      have hleft : z ∈ tsupport (fun y : ℝ × GKEK.Phase d => θ y.1) :=
        tsupport_mul_subset_left hz
      exact ⟨hθsupport (tsupport_comp_subset_preimage θ continuous_fst hleft),
        Set.mem_univ _⟩
    have hphaseFactor := cauchyTimeIntegral_spacetimeMomentumPartialFactor θ φ
      hφ.1 i
    have hweak := hGweak' ψ hψtest hψD i
    obtain ⟨Cθ, hCθ⟩ := hθ.continuous.bounded_above_of_compact_support hθcompact
    have hθmeas : AEStronglyMeasurable
        (fun z : ℝ × GKEK.Phase d => θ z.1) μA :=
      (hθ.continuous.comp continuous_fst).aestronglyMeasurable
    have hθbd : ∀ᵐ z ∂μA, ‖θ z.1‖ ≤ Cθ :=
      Filter.Eventually.of_forall fun z => hCθ z.1
    have hAθ : Integrable (fun z => θ z.1 * Afun z) μA := by
      exact (hAprod.bdd_mul hθmeas hθbd).congr (by
        filter_upwards [] with z
        ring)
    have hBθ : Integrable (fun z => θ z.1 * Bfun z) μA := by
      exact (hBprod.bdd_mul hθmeas hθbd).congr (by
        filter_upwards [] with z
        ring)
    have hμeq : μA = (volume.prod volume).restrict
        (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      simpa [μA, μT] using
        (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (Ioo 0 T))
    have hweak' : (∫ z, θ z.1 * Afun z ∂μA) =
        -∫ z, θ z.1 * Bfun z ∂μA := by
      have hleft : (∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
          (Function.uncurry u z) * GKEK.spacetimeMomentumPartial ψ i z
            ∂(volume.prod volume)) = ∫ z, θ z.1 * Afun z ∂μA := by
        rw [← hμeq]
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hphaseFactor z.1 z.2]
        rcases z with ⟨t, x⟩
        simp only [Function.uncurry_apply_pair, Afun]
        change u t x * (θ t * phaseMomentumPartial φ i x) =
          θ t * (u t x * phaseMomentumPartial φ i x)
        ring
      have hright : (∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
          G z i * ψ z ∂(volume.prod volume)) = ∫ z, θ z.1 * Bfun z ∂μA := by
        rw [← hμeq]
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp [Bfun, ψ]
        ring
      calc
        _ = ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
            (Function.uncurry u z) * GKEK.spacetimeMomentumPartial ψ i z
              ∂(volume.prod volume) := hleft.symm
        _ = -∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
            G z i * ψ z ∂(volume.prod volume) := hweak
        _ = _ := by rw [hright]
    have hAiter : (∫ z, θ z.1 * Afun z ∂μA) =
        ∫ t, θ t * At t ∂μT := by
      calc
        _ = ∫ t, ∫ x, θ t * Afun (t, x) ∂volume ∂μT := integral_prod _ hAθ
        _ = _ := by simp [At, Afun, integral_const_mul]
    have hBiter : (∫ z, θ z.1 * Bfun z ∂μA) =
        ∫ t, θ t * Bt t ∂μT := by
      calc
        _ = ∫ t, ∫ x, θ t * Bfun (t, x) ∂volume ∂μT := integral_prod _ hBθ
        _ = _ := by simp [Bt, Bfun, integral_const_mul]
    have htime : (∫ t, θ t * At t ∂μT) +
        (∫ t, θ t * Bt t ∂μT) = 0 := by
      rw [← hAiter, ← hBiter]
      linarith [hweak']
    have hθAt : Integrable (fun t => θ t * At t) μT := by
      simpa [At, Afun, μA, μT, integral_const_mul] using hAθ.integral_prod_left
    have hθBt : Integrable (fun t => θ t * Bt t) μT := by
      simpa [Bt, Bfun, μA, μT, integral_const_mul] using hBθ.integral_prod_left
    have htestT : ∫ t, θ t * S t ∂μT = 0 := by
      calc
        _ = ∫ t, θ t * At t + θ t * Bt t ∂μT := by
          apply integral_congr_ae
          filter_upwards [] with t
          simp [S]
          ring
        _ = _ := by rw [integral_add hθAt hθBt]; exact htime
    have htestRestricted : ∫ t in Ioo 0 T, θ t * S t ∂volume = 0 := by
      simpa [μT] using htestT
    have hsupportS : tsupport (fun t => θ t * S t) ⊆ Ioo 0 T :=
      tsupport_mul_subset_left.trans hθsupport
    have hglobal : ∫ t, θ t * S t ∂volume = ∫ t in Ioo 0 T, θ t * S t ∂volume :=
      cauchyTimeIntegral_integralEqOfTSupportSubset measurableSet_Ioo hsupportS
    exact hglobal.trans htestRestricted
  have hSOn : IntegrableOn S (Ioo 0 T) volume := by
    simpa [μT, IntegrableOn] using hSt
  have hSli : LocallyIntegrableOn S (Ioo 0 T) volume := hSOn.locallyIntegrableOn
  have hSzero := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hSli
    (by
      intro θ hθ hθcompact hθsupport
      simpa [smul_eq_mul] using htestIdentity θ hθ hθcompact hθsupport)
  have hSAE : S =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [hSzero] with t ht
    exact ht
  have hSaeIcc : S =ᵐ[volume.restrict (Icc a b)] 0 := by
    have hIeq : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    have hIle : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono_set volume (by
        intro t ht
        exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩)
    rw [hIeq]
    exact hSAE.filter_mono (ae_mono hIle)
  have hAtIcc : Integrable At (volume.restrict (Icc a b)) := by
    have hIeq : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    rw [hIeq]
    exact hAt.mono_measure (Measure.restrict_mono_set volume (by
      intro t ht
      exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩))
  have hBtIcc : Integrable Bt (volume.restrict (Icc a b)) := by
    have hIeq : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    rw [hIeq]
    exact hBt.mono_measure (Measure.restrict_mono_set volume (by
      intro t ht
      exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩))
  have hTimePair : (∫ t in Icc a b, At t ∂volume) =
      -∫ t in Icc a b, Bt t ∂volume := by
    have hsum : (∫ t in Icc a b, S t ∂volume) = 0 := by
      calc
        _ = ∫ t in Icc a b, (0 : ℝ) ∂volume := by
          apply integral_congr_ae
          exact hSaeIcc
        _ = 0 := by simp
    dsimp [S] at hsum
    rw [integral_add hAtIcc hBtIcc] at hsum
    linarith
  have hAstrip : Integrable Afun μA := hAprod
  have hBstrip : Integrable Bfun μA := hBprod
  have hFubA := cauchyTimeIntegral_fubiniIcc T a b ha hab hb Afun hAstrip
  have hFubB := cauchyTimeIntegral_fubiniIcc T a b ha hab hb Bfun hBstrip
  have hleftW : (∫ x, W x * P x ∂volume) = ∫ t in Icc a b, At t ∂volume := by
    calc
      _ = ∫ x, ∫ t in Icc a b, u t x * P x ∂volume ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hW x]
        simp [integral_mul_const]
      _ = _ := by simpa [At, Afun] using hFubA
  have hGWavgVol : G_W =ᵐ[volume]
      (fun x => ∫ t in Icc a b, G (t, x) ∂volume) := by
    apply ae_iff.mpr
    apply hVolAC
    exact ae_iff.mp hGWavg
  have hGWcoordLocallyIntegrable :
      LocallyIntegrableOn (fun x => G_W x i) Set.univ volume := by
    rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
    intro K hKsub hK
    letI instCauchyTimeIntegralAverageCoordinateFinite :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have hmem := (hGWloc K hK hKsub).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)
    exact hmem.integrable (by norm_num)
  have hGWphi : Integrable (fun x => G_W x i * φ x) volume :=
    cauchyTimeIntegral_integrableMulLocalPhaseTest (fun x => G_W x i) φ
      hGWcoordLocallyIntegrable hφ
  have hGsections : ∀ᵐ x ∂ν,
      AEStronglyMeasurable (fun t => G (t, x)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => ‖G (t, x)‖ ^ 2) (volume.restrict (Ioo a b)) := by
    let μt : Measure ℝ := volume.restrict (Ioo a b)
    have htime : Ioo a b ⊆ Ioo 0 T := by
      intro t ht
      exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
    have hprodle : μt.prod ν ≤ μT.prod ν :=
      Measure.prod_mono (Measure.restrict_mono_set volume htime) le_rfl
    have hGsm : AEStronglyMeasurable G (μt.prod ν) :=
      hG.aestronglyMeasurable.mono_measure hprodle
    have hGsq0 : Integrable (fun z => ‖G z‖ ^ 2) (μT.prod ν) := by
      simpa using hG.integrable_norm_rpow (by norm_num) (by norm_num)
    have hGsq : Integrable (fun z => ‖G z‖ ^ 2) (μt.prod ν) :=
      hGsq0.mono_measure hprodle
    filter_upwards [hGsm.prod_swap.prodMk_left, hGsq.prod_left_ae] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hGsectionsVol : ∀ᵐ x ∂volume,
      AEStronglyMeasurable (fun t => G (t, x)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => ‖G (t, x)‖ ^ 2) (volume.restrict (Ioo a b)) :=
    by
      apply ae_iff.mpr
      apply hVolAC
      exact ae_iff.mp hGsections
  have hAvgB : (∫ x, (∫ t in Icc a b, G (t, x) ∂volume) i * φ x ∂volume) =
      ∫ x, ∫ t in Icc a b, Bfun (t, x) ∂volume ∂volume := by
    apply integral_congr_ae
    filter_upwards [hGsectionsVol] with x hx
    let μI : Measure ℝ := volume.restrict (Icc a b)
    have hIeq : μI = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    have hsmI : AEStronglyMeasurable (fun t => G (t, x)) μI := by
      rw [hIeq]
      exact hx.1
    have hsqI : Integrable (fun t => ‖G (t, x)‖ ^ 2) μI := by
      rw [hIeq]
      exact hx.2
    letI instCauchyTimeIntegralAverageSectionFinite : IsFiniteMeasure μI :=
      ⟨by simp [μI]⟩
    have hsecMem : MemLp (fun t => G (t, x)) (2 : ℝ≥0∞) μI :=
      (memLp_two_iff_integrable_sq_norm hsmI).2 hsqI
    have hsecInt : Integrable (fun t => G (t, x)) μI :=
      hsecMem.integrable (by norm_num)
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hsecInt
    have hprojCoordμ : (∫ t, (G (t, x)).ofLp i ∂μI) =
        (∫ t, G (t, x) ∂μI).ofLp i := by
      simpa only [EuclideanSpace.coe_proj] using hproj
    have hprojCoord : (∫ t in Icc a b, (G (t, x)).ofLp i ∂volume) =
        (∫ t in Icc a b, G (t, x) ∂volume).ofLp i := by
      simpa [μI] using hprojCoordμ
    change ((∫ t in Icc a b, G (t, x) ∂volume).ofLp i) * φ x =
      ∫ t in Icc a b, Bfun (t, x) ∂volume
    calc
      _ = (∫ t in Icc a b, (G (t, x)).ofLp i ∂volume) * φ x := by
        rw [hprojCoord]
      _ = ∫ t in Icc a b, (G (t, x)).ofLp i * φ x ∂volume := by
        symm
        exact integral_mul_const (μ := volume.restrict (Icc a b))
          (φ x) (fun t => (G (t, x)).ofLp i)
      _ = ∫ t in Icc a b, Bfun (t, x) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with t
        simp [Bfun]
  have hrightW : (∫ x, G_W x i * φ x ∂volume) =
      ∫ t in Icc a b, Bt t ∂volume := by
    have hFubB := cauchyTimeIntegral_fubiniIcc T a b ha hab hb Bfun hBprod
    calc
      _ = ∫ x, (∫ t in Icc a b, G (t, x) ∂volume) i * φ x ∂volume := by
        apply integral_congr_ae
        filter_upwards [hGWavgVol] with x hx
        rw [hx]
      _ = ∫ x, ∫ t in Icc a b, Bfun (t, x) ∂volume ∂volume := hAvgB
      _ = ∫ t in Icc a b, Bt t ∂volume := by simpa [Bt, Bfun] using hFubB
  have hWeakTest : ∫ x, W x * P x ∂volume = -∫ x, G_W x i * φ x ∂volume := by
    rw [hleftW, hTimePair, hrightW]
  simpa [P] using hWeakTest

/-- Equation (eq:cauchy-time-integral). The supplied Cauchy solution has one spacetime weak
momentum-gradient witness on every positive finite strip. -/
theorem cauchy_time_integral_spacetime_gradient {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
      hU_nonneg hU_confined γ hγ ε hε f g κ u) :
    ∃ G_u : ℝ × GKEK.Phase d → GKEK.Pos d,
      MemLp G_u (2 : ℝ≥0∞)
        ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
        (Function.uncurry u) G_u := by
  rcases hu with ⟨_, _, _, _, _, _, _, huStrips⟩
  rcases huStrips T hT with ⟨_, _, _, hgraph, _, _, _⟩
  rcases hgraph with ⟨G_u, _, hGmem, hGweak⟩
  exact ⟨G_u, hGmem, hGweak⟩

/-- Equation (eq:cauchy-time-integral). Integrating a Cauchy solution over a time interval gives the
ordinary weak equation and the time-averaged weak momentum gradient, with its Gibbs `L²` estimate.
-/
theorem cauchy_time_integral {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
      hU_nonneg hU_confined γ hγ ε hε f g κ u)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ T) :
    let W : GKEK.Phase d → ℝ := fun x =>
      ∫ τ in Set.Icc t₁ t₂, u τ x ∂volume
    GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε W
      (fun x => u t₁ x - u t₂ x +
        (∫ τ in Set.Icc t₁ t₂, g (τ, x) ∂volume) - κ x * W x) ∧
      ∃ G_u : ℝ × GKEK.Phase d → GKEK.Pos d,
        MemLp G_u (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
        GKEK.HasWeakMomentumGradientSpacetimeOn
          (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
          (Function.uncurry u) G_u ∧
        ∃ G_W : GKEK.Phase d → GKEK.Pos d,
          MemLp G_W (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
          GKEK.HasWeakMomentumGradientOn Set.univ W G_W ∧
          G_W =ᵐ[GKEK.gibbs U ε]
            (fun x => ∫ τ in Set.Icc t₁ t₂, G_u (τ, x) ∂volume) ∧
          (∫ x, ‖G_W x‖ ^ 2 ∂GKEK.gibbs U ε) ≤
            (t₂ - t₁) *
              (∫ τ in Set.Icc t₁ t₂,
                ∫ x, ‖G_u (τ, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) := by
  let W : GKEK.Phase d → ℝ := fun x =>
    ∫ τ in Set.Icc t₁ t₂, u τ x ∂volume
  have hW : ∀ x, W x = ∫ τ in Set.Icc t₁ t₂, u τ x ∂volume := fun _ => rfl
  rcases hu with ⟨_, _, _, _, _, _, _, huStrips⟩
  have hsol := huStrips T hT
  have hinterval := cauchyTimeIntegral_intervalWeakEquation direction U
    hU_lip hU_nonneg γ ε T hγ hε hT f g κ u hsol t₁ t₂ ht₁ ht₁₂ ht₂ W hW
  obtain ⟨huTop, _, _, _⟩ := cauchyTimeIntegral_openLebesgueBounds direction U γ ε T
    hT f g κ u hsol
  rcases hsol.graph with ⟨G_u, _, hGmem, hGweak⟩
  have haverage := cauchyTimeIntegral_averageGradientHasWeakMomentum U hU_lip
    ε T t₁ t₂ hε hT ht₁ ht₁₂ ht₂ u huTop W hW G_u hGmem hGweak
  change GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε W
      (fun x => u t₁ x - u t₂ x +
        (∫ τ in Set.Icc t₁ t₂, g (τ, x) ∂volume) - κ x * W x) ∧ _
  exact ⟨hinterval, ⟨G_u, hGmem, hGweak, haverage⟩⟩

end GKEK.Internal.Wells

end
