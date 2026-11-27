/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqAbsorbedAverageEquation
public import GeometricKineticEK.Helper.Wells.EqCauchyEnergy
public import GeometricKineticEK.Helper.Wells.EqCauchyTimeIntegral
public import GeometricKineticEK.Helper.Wells.PropAbsorbedDecayComparison

/-! # Weighted energy estimates for the absorbed time average -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

set_option linter.style.haveILetI false in
private theorem absorbedDecayAverageEnergy_locallyIntegrableOfLocallyMemLp
    {d : ℕ} {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hKmem := hf K hK hKD
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instWellsAbsorbedAverageEnergyFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  exact hKmem.integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem absorbedDecayAverageEnergy_phaseLocallyIntegrableOfLocallyMemLp
    {d : ℕ} {D : Set (GKEK.Phase d)} (hD : IsOpen D)
    (f : GKEK.Phase d → ℝ) (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hKmem := hf K hK hKD
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instWellsAbsorbedAverageEnergyPhaseFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  exact hKmem.integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem absorbedDecayAverageEnergy_coordLocallyIntegrable {d : ℕ}
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    LocallyIntegrableOn (fun z => G z i) D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hKmem := hG K hK hKD
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instWellsAbsorbedAverageEnergyCoordFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  have hKcoord : MemLp (fun z => G z i) 2 (volume.restrict K) := by
    change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (G z))
      2 (volume.restrict K)
    exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hKcoord.integrable (by norm_num)

private theorem absorbedDecayAverageEnergy_weakGradientsAgree {d : ℕ}
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    {u : ℝ × GKEK.Phase d → ℝ}
    {G H : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (hH : GKEK.HasWeakMomentumGradientSpacetimeOn D u H) :
    G =ᵐ[volume.restrict D] H := by
  have hcomponent (i : Fin d) : ∀ᵐ z ∂volume, z ∈ D → G z i = H z i := by
    have hGcoord := absorbedDecayAverageEnergy_coordLocallyIntegrable hD G hG.2.2.2.1 i
    have hHcoord := absorbedDecayAverageEnergy_coordLocallyIntegrable hD H hH.2.2.2.1 i
    have hloc : LocallyIntegrableOn (fun z => G z i - H z i) D volume :=
      hGcoord.sub hHcoord
    have hzero : ∀ᵐ z ∂volume, z ∈ D → G z i - H z i = 0 :=
      hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
        intro ψ hψsmooth hψcompact hψsupport
        have hprod (F : ℝ × GKEK.Phase d → GKEK.Pos d)
            (hF : LocallyIntegrableOn (fun z => F z i) D volume) :
            Integrable (fun z => F z i * ψ z) volume := by
          have hlocprod := hF.mul_continuousOn hψsmooth.continuous.continuousOn
            hD.isLocallyClosed
          have hprodK : IntegrableOn (fun z => F z i * ψ z) (tsupport ψ) volume :=
            hlocprod.integrableOn_compact_subset hψsupport hψcompact
          have hsupp : Function.support (fun z => F z i * ψ z) ⊆ tsupport ψ := by
            intro z hz
            apply subset_tsupport ψ
            apply Function.mem_support.mpr
            intro hψz
            apply hz
            simp [hψz]
          exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
        have hGcoord := absorbedDecayAverageEnergy_coordLocallyIntegrable hD G hG.2.2.2.1 i
        have hHcoord := absorbedDecayAverageEnergy_coordLocallyIntegrable hD H hH.2.2.2.1 i
        have hGprod := hprod G hGcoord
        have hHprod := hprod H hHcoord
        have hTest : GKEK.IsSmoothCompactTimePhaseTest ψ := ⟨hψsmooth, hψcompact⟩
        have hGibp := hG.2.2.2.2 ψ hTest hψsupport i
        have hHibp := hH.2.2.2.2 ψ hTest hψsupport i
        have hset : ∫ z in D, (G z i - H z i) * ψ z ∂volume = 0 := by
          rw [show (fun z => (G z i - H z i) * ψ z) =
            (fun z => G z i * ψ z - H z i * ψ z) by funext z; ring]
          rw [integral_sub hGprod.integrableOn hHprod.integrableOn]
          have hGtest : (∫ z in D, G z i * ψ z ∂volume) =
              -(∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
            linarith [hGibp]
          have hHtest : (∫ z in D, H z i * ψ z ∂volume) =
              -(∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
            linarith [hHibp]
          rw [hGtest, hHtest]
          ring
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)]
        · simpa [smul_eq_mul, mul_comm] using hset
        · intro z hz
          have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hψsupport hs))
          simp [hψz])
    filter_upwards [hzero] with z hz
    intro hzD
    exact sub_eq_zero.mp (hz hzD)
  have hAll : ∀ᵐ z ∂volume, ∀ i : Fin d, z ∈ D → G z i = H z i :=
    ae_all_iff.2 hcomponent
  apply (ae_restrict_iff' hD.measurableSet).2
  filter_upwards [hAll] with z hz
  intro hzD
  ext i
  exact hz i hzD

private theorem absorbedDecayAverageEnergy_eLpNormSq
    {α : Type*} [MeasurableSpace α] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) (f : α → E) (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f (2 : ℝ≥0∞) μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hroot : (eLpNorm f (2 : ℝ≥0∞) μ).toReal =
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
        (by norm_num) (by simp) hf.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num
  rw [hroot, Real.sq_sqrt]
  exact integral_nonneg fun x => sq_nonneg ‖f x‖

private theorem absorbedDecayAverageEnergy_gibbsLeVolume {d : ℕ}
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
private theorem absorbedDecayAverageEnergy_timeIntegralBound {d : ℕ}
    {T t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) (hT : t + τ = T)
    (F : ℝ × GKEK.Phase d → ℝ)
    (hF : GKEK.EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume,
      ‖∫ s in Icc t (t + τ), F (s, x) ∂volume‖ ≤ τ * M := by
  let μt : Measure ℝ := volume.restrict (Ioo t (t + τ))
  let μtv : Measure (ℝ × GKEK.Phase d) := μt.prod volume
  let D : Set (ℝ × GKEK.Phase d) := Icc 0 T ×ˢ univ
  let μD : Measure (ℝ × GKEK.Phase d) := volume.restrict D
  have htime : Ioo t (t + τ) ⊆ Icc 0 T := by
    intro s hs
    rw [← hT]
    exact ⟨le_trans ht hs.1.le, hs.2.le⟩
  have hprodVol : μtv = volume.restrict (Ioo t (t + τ) ×ˢ univ) := by
    dsimp [μtv, μt]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hDle : μtv ≤ μD := by
    calc
      μtv ≤ volume.restrict (Ioo t (t + τ) ×ˢ univ) := by rw [hprodVol]
      _ ≤ μD := by
        apply Measure.restrict_mono_set
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        exact ⟨htime hs, Set.mem_univ _⟩
  have hFmem : MemLp F (⊤ : ℝ≥0∞) μD := by
    simpa [GKEK.EssentiallyBoundedOn, D, μD] using hF
  let M : ℝ := lpNorm F (⊤ : ℝ≥0∞) μD
  have hM : 0 ≤ M := by dsimp [M]; exact lpNorm_nonneg
  have hFbound : ∀ᵐ z ∂μD, ‖F z‖ ≤ M := by
    simpa [M] using (ae_le_lpNorm_exponent_top hFmem)
  let Fm : ℝ × GKEK.Phase d → ℝ := hFmem.aestronglyMeasurable.mk F
  have hFmMeas : Measurable Fm := hFmem.aestronglyMeasurable.measurable_mk
  have hFae : F =ᵐ[μD] Fm := hFmem.aestronglyMeasurable.ae_eq_mk
  have hFmBound : ∀ᵐ z ∂μD, ‖Fm z‖ ≤ M := by
    filter_upwards [hFae, hFbound] with z hEq hz
    simpa [hEq] using hz
  have hFmBoundTV : ∀ᵐ z ∂μtv, ‖Fm z‖ ≤ M :=
    (ae_mono hDle) hFmBound
  have hFmAe : F =ᵐ[μtv] Fm := (ae_mono hDle) hFae
  haveI instWellsAbsorbedAverageEnergySFiniteTime : SFinite μt := by
    dsimp [μt]
    infer_instance
  haveI instWellsAbsorbedAverageEnergySFiniteVolume :
      SFinite (volume : Measure (GKEK.Phase d)) := inferInstance
  let hswap := MeasureTheory.Measure.measurePreserving_swap
    (μ := (volume : Measure (GKEK.Phase d))) (ν := μt)
  have hFmBoundSwap : ∀ᵐ z ∂(volume.prod μt), ‖Fm (z.2, z.1)‖ ≤ M := by
    simpa [Prod.swap] using hswap.quasiMeasurePreserving.ae hFmBoundTV
  have hFmSections := MeasureTheory.Measure.ae_ae_of_ae_prod hFmBoundSwap
  have hFSectionsEq : ∀ᵐ x ∂volume,
      (fun s => F (s, x)) =ᵐ[μt] (fun s => Fm (s, x)) := by
    have hFaeSwap := hswap.quasiMeasurePreserving.ae_eq_comp hFmAe
    have h := MeasureTheory.Measure.ae_ae_eq_curry_of_prod hFaeSwap
    filter_upwards [h] with x hx
    change (fun s => F (s, x)) =ᵐ[μt] (fun s => Fm (s, x)) at hx
    exact hx
  have htimeFinite : IsFiniteMeasure μt := by
    dsimp [μt]
    infer_instance
  have hbound : ∀ᵐ x ∂volume,
      ‖∫ s, F (s, x) ∂μt‖ ≤ τ * M := by
    filter_upwards [hFmSections, hFSectionsEq] with x hboundx heqx
    have hsectionSM : AEStronglyMeasurable (fun s => Fm (s, x)) μt := by
      exact (hFmMeas.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
        |>.aestronglyMeasurable
    have hsectionInt : Integrable (fun s => Fm (s, x)) μt :=
      Integrable.of_bound hsectionSM M hboundx
    have hsectionFInt : Integrable (fun s => F (s, x)) μt :=
      hsectionInt.congr heqx.symm
    have hnormInt : Integrable (fun s => ‖Fm (s, x)‖) μt := hsectionInt.norm
    have hnorm : ‖∫ s, F (s, x) ∂μt‖ ≤ ∫ s, ‖Fm (s, x)‖ ∂μt := by
      rw [integral_congr_ae heqx]
      exact norm_integral_le_integral_norm _
    have hconst : Integrable (fun _ : ℝ => M) μt := integrable_const M
    have hmono : ∫ s, ‖Fm (s, x)‖ ∂μt ≤ ∫ s, M ∂μt :=
      integral_mono_ae hnormInt hconst hboundx
    have htimeReal : μt.real univ = τ := by
      simp [μt, hτ.le]
    have hconstIntegral : ∫ s, M ∂μt = τ * M := by
      simp [integral_const, htimeReal, smul_eq_mul]
    exact hnorm.trans (hmono.trans_eq hconstIntegral)
  refine ⟨M, ?_⟩
  constructor
  · exact hM
  filter_upwards [hbound] with x hx
  simpa [μt, integral_Icc_eq_integral_Ioo] using hx

set_option linter.style.haveILetI false in
private theorem absorbedDecayAverageEnergy_weightedAverageBound {d : ℕ}
    {ν : Measure (GKEK.Phase d)} [SFinite ν] [IsFiniteMeasure ν]
    {t T : ℝ} (ht : 0 ≤ t) (htT : t < T)
    (κ : GKEK.Phase d → ℝ) (hκ : MemLp κ (⊤ : ℝ≥0∞) ν)
    (hκnonneg : ∀ x, 0 ≤ κ x)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hu : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod ν))
    (W : GKEK.Phase d → ℝ) (hW : MemLp W 2 ν)
    (hWval : ∀ x, W x = ∫ s in Icc t T, u s x ∂volume) :
    ∫ x, κ x * W x ^ 2 ∂ν ≤
      (T - t) * ∫ s in Ioc t T, ∫ x, κ x * u s x ^ 2 ∂ν ∂volume := by
  let μt : Measure ℝ := volume.restrict (Ioo t T)
  let μ : Measure (ℝ × GKEK.Phase d) := μt.prod ν
  have htimeSub : Ioo t T ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨lt_of_le_of_lt ht hs.1, hs.2⟩
  have hμle : μ ≤ (volume.restrict (Ioo 0 T)).prod ν := by
    dsimp [μ, μt]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htimeSub) le_rfl
  have hu2Global : Integrable
      (fun z : ℝ × GKEK.Phase d => ‖u z.1 z.2‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod ν) := by
    exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hu2 : Integrable (fun z : ℝ × GKEK.Phase d => ‖u z.1 z.2‖ ^ 2) μ :=
    hu2Global.mono_measure hμle
  have huSM : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => u z.1 z.2) μ := by
    exact hu.aestronglyMeasurable.mono_measure hμle
  have hκμ : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) (⊤ : ℝ≥0∞) μ := by
    simpa [μ, μt] using hκ.comp_snd μt
  have hu2Lp : MemLp (fun z : ℝ × GKEK.Phase d => ‖u z.1 z.2‖ ^ 2)
      (1 : ℝ≥0∞) μ := memLp_one_iff_integrable.mpr hu2
  have hweighted : Integrable
      (fun z : ℝ × GKEK.Phase d => κ z.2 * ‖u z.1 z.2‖ ^ 2) μ :=
    MemLp.integrable_mul hκμ hu2Lp
  have hsections : ∀ᵐ x ∂ν,
      AEStronglyMeasurable (fun s => u s x) μt ∧
      Integrable (fun s => ‖u s x‖ ^ 2) μt := by
    filter_upwards [huSM.prod_swap.prodMk_left, hu2.prod_left_ae] with x hsm hint
    exact ⟨hsm, hint⟩
  have hmeasure : μt.real Set.univ = T - t := by
    simp [μt, htT.le]
  have hpoint : ∀ᵐ x ∂ν,
      W x ^ 2 ≤ (T - t) * ∫ s, ‖u s x‖ ^ 2 ∂μt := by
    filter_upwards [hsections] with x hx
    let hsec : MemLp (fun s => u s x) (2 : ℝ≥0∞) μt :=
      (memLp_two_iff_integrable_sq_norm hx.1).2 hx.2
    have hsecInt : Integrable (fun s => u s x) μt := hsec.integrable (by norm_num)
    have hnorm : ‖∫ s, u s x ∂μt‖ ≤ ∫ s, ‖u s x‖ ∂μt :=
      norm_integral_le_integral_norm _
    have hcs : ∫ s, ‖u s x‖ * 1 ∂μt ≤
        (∫ s, ‖u s x‖ ^ (2 : ℝ) ∂μt) ^ (1 / 2 : ℝ) *
          (∫ s, (1 : ℝ) ^ (2 : ℝ) ∂μt) ^ (1 / 2 : ℝ) := by
      apply integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (by
        rw [Real.holderConjugate_iff]
        norm_num)
      · exact ae_of_all _ (fun _ => norm_nonneg _)
      · exact ae_of_all _ (fun _ => zero_le_one)
      · simpa using hsec.norm
      · exact memLp_const (1 : ℝ)
    have hcs' : ∫ s, ‖u s x‖ ∂μt ≤
        (∫ s, ‖u s x‖ ^ 2 ∂μt) ^ (1 / 2 : ℝ) * (T - t) ^ (1 / 2 : ℝ) := by
      simpa [integral_mul_const, Real.rpow_natCast, hmeasure] using hcs
    have hWnorm : ‖W x‖ ≤ ∫ s, ‖u s x‖ ∂μt := by
      rw [hWval x]
      simpa [μt, integral_Icc_eq_integral_Ioo] using norm_integral_le_integral_norm
        (fun s => u s x)
    have hI_nonneg : 0 ≤ ∫ s, ‖u s x‖ ^ 2 ∂μt :=
      integral_nonneg (fun _ => sq_nonneg _)
    have htimeNonneg : 0 ≤ T - t := sub_nonneg.mpr htT.le
    calc
      W x ^ 2 = ‖W x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ((∫ s, ‖u s x‖ ^ 2 ∂μt) ^ (1 / 2 : ℝ) *
          (T - t) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        exact hWnorm.trans hcs'
      _ = (T - t) * ∫ s, ‖u s x‖ ^ 2 ∂μt := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hI_nonneg,
          ← Real.sqrt_eq_rpow, Real.sq_sqrt htimeNonneg]
        ring
  have hu2x : Integrable (fun x => ∫ s, ‖u s x‖ ^ 2 ∂μt) ν := by
    simpa [μ, μt] using hu2.swap.integral_prod_left
  have hκu2x : Integrable
      (fun x => κ x * ∫ s, ‖u s x‖ ^ 2 ∂μt) ν := by
    have hκmem := hκ
    have hu2xLp : MemLp (fun x => ∫ s, ‖u s x‖ ^ 2 ∂μt) 1 ν :=
      memLp_one_iff_integrable.mpr hu2x
    exact MemLp.integrable_mul hκmem hu2xLp
  have hW2 : Integrable (fun x => W x ^ 2) ν := hW.integrable_sq
  have hW2Lp : MemLp (fun x => W x ^ 2) 1 ν := memLp_one_iff_integrable.mpr hW2
  have hκW2 : Integrable (fun x => κ x * W x ^ 2) ν :=
    MemLp.integrable_mul hκ hW2Lp
  have hmajor : Integrable
      (fun x => (T - t) * (κ x * ∫ s, ‖u s x‖ ^ 2 ∂μt)) ν :=
    hκu2x.const_mul (T - t)
  have hpoint' : ∀ᵐ x ∂ν,
      κ x * W x ^ 2 ≤ (T - t) * (κ x * ∫ s, ‖u s x‖ ^ 2 ∂μt) := by
    filter_upwards [hpoint] with x hx
    calc
      κ x * W x ^ 2 ≤ κ x * ((T - t) * ∫ s, ‖u s x‖ ^ 2 ∂μt) :=
        mul_le_mul_of_nonneg_left hx (hκnonneg x)
      _ = (T - t) * (κ x * ∫ s, ‖u s x‖ ^ 2 ∂μt) := by ring
  have hbound := integral_mono_ae hκW2 hmajor hpoint'
  have hFubini :
      (∫ x, κ x * ∫ s, ‖u s x‖ ^ 2 ∂μt ∂ν) =
        ∫ s, ∫ x, κ x * ‖u s x‖ ^ 2 ∂ν ∂μt := by
    calc
      _ = ∫ x, ∫ s, κ x * ‖u s x‖ ^ 2 ∂μt ∂ν := by
        apply integral_congr_ae
        filter_upwards with x
        rw [integral_const_mul]
      _ = ∫ z, κ z.2 * ‖u z.1 z.2‖ ^ 2 ∂μ :=
        (integral_prod_symm _ hweighted).symm
      _ = _ := integral_prod _ hweighted
  have hbound' :
      ∫ x, κ x * W x ^ 2 ∂ν ≤
        (T - t) * ∫ s, ∫ x, κ x * ‖u s x‖ ^ 2 ∂ν ∂μt := by
    calc
      _ ≤ ∫ x, (T - t) * (κ x * ∫ s, ‖u s x‖ ^ 2 ∂μt) ∂ν := hbound
      _ = (T - t) * ∫ x, κ x * ∫ s, ‖u s x‖ ^ 2 ∂μt ∂ν := integral_const_mul _ _
      _ = _ := congrArg ((T - t) * ·) hFubini
  calc
    _ ≤ (T - t) * ∫ s, ∫ x, κ x * ‖u s x‖ ^ 2 ∂ν ∂μt := hbound'
    _ = (T - t) * ∫ s in Ioc t T, ∫ x, κ x * u s x ^ 2 ∂ν ∂volume := by
      congr 1
      simp [μt, integral_Ioc_eq_integral_Ioo, Real.norm_eq_abs, sq_abs]

/- The public proof uses the three analytic inputs below. Its only additional helper identifies
their spacetime weak-gradient representatives by distributional uniqueness. -/

set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in -- The nested Fubini and energy estimates exceed the default allowance.
/-- The average energy step in the proof of Proposition (prop:absorbed-decay). The averaged solution
has the source, gradient and weighted energy bounds stated in the manuscript. -/
theorem absorbed_decay_average_energy {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (_hε_le : ε ≤ 1)
    (κ : GKEK.Phase d → ℝ) (hκ : ∀ x, 0 ≤ κ x ∧ κ x ≤ 2)
    (varpi : ℝ → GKEK.Phase d → ℝ)
    (hvarpi : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0) κ varpi)
    (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 < τ) :
    let W : GKEK.Phase d → ℝ := fun x =>
      ∫ s in Set.Icc t (t + τ), varpi s x ∂volume
    let r : GKEK.Phase d → ℝ := fun x =>
      varpi t x - varpi (t + τ) x - κ x * W x
    MemLp W 2 (GKEK.gibbs U ε) ∧ MemLp r 2 (GKEK.gibbs U ε) ∧
      ∃ G : GKEK.Phase d → GKEK.Pos d,
        MemLp G 2 (GKEK.gibbs U ε) ∧
        GKEK.HasWeakMomentumGradientOn Set.univ W G ∧
        GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε W r ∧
        (eLpNorm G 2 (GKEK.gibbs U ε)).toReal ^ 2 ≤
          τ / (2 * γ * ε) * (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 ∧
        (∫ x, κ x * W x ^ 2 ∂GKEK.gibbs U ε) ≤
          τ / 2 * (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 ∧
        (eLpNorm r 2 (GKEK.gibbs U ε)).toReal ^ 2 ≤
          (6 + 3 * τ) * (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 := by
  classical
  let W : GKEK.Phase d → ℝ := fun x =>
    ∫ s in Set.Icc t (t + τ), varpi s x ∂volume
  let r : GKEK.Phase d → ℝ := fun x => varpi t x - varpi (t + τ) x - κ x * W x
  let T : ℝ := t + τ
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  have hEq := absorbed_average_equation U hU_lip hU_nonneg hU_confined
    γ ε hγ hε κ varpi hvarpi t τ ht hτ
  have hEnergy := cauchy_energy hd .forward U hU_lip hU_nonneg hU_confined
    γ ε hγ hε (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) κ varpi hvarpi T hT
  obtain ⟨GE, hUMem, hGEMem, hGEWeak, hEnergyRaw⟩ := hEnergy
  have hTime := cauchy_time_integral .forward U hU_lip hU_nonneg hU_confined
    γ ε T hγ hε hT (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) κ varpi hvarpi
    t T ht htT le_rfl
  obtain ⟨Gu, hGuMem, hGuWeak, GW, hGWmem, hGWWeak, hGWae, hGWbound⟩ := hTime.2
  have hstrip : GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) κ varpi := by
    unfold GKEK.Internal.Wells.kineticCauchySolution at hvarpi
    exact hvarpi.2.2.2.2.2.2.2 T hT
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  letI instWellsAverageEnergyGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.kineticCauchyEnergyGibbsFinite U ε hε hU_lip hU_confined
  have hGibbsLe := absorbedDecayAverageEnergy_gibbsLeVolume U ε hε hU_nonneg
  have hκTop : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn, Measure.restrict_univ] using
      hvarpi.2.2.2.2.1
  have hκGibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hκTop.mono_measure hGibbsLe
  have hκμ : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) (⊤ : ℝ≥0∞) μ := by
    simpa [μ] using hκGibbs.comp_snd (volume.restrict (Ioo 0 T))
  have hU2 : Integrable (fun z : ℝ × GKEK.Phase d => (varpi z.1 z.2) ^ 2) μ := by
    simpa [μ, Function.uncurry] using hUMem.integrable_sq
  have hU2Lp : MemLp (fun z : ℝ × GKEK.Phase d => (varpi z.1 z.2) ^ 2)
      (1 : ℝ≥0∞) μ := memLp_one_iff_integrable.mpr hU2
  have hAbsProd : Integrable
      (fun z : ℝ × GKEK.Phase d => κ z.2 * (varpi z.1 z.2) ^ 2) μ :=
    MemLp.integrable_mul hκμ hU2Lp
  have hAbsRate : Integrable
      (fun s => ∫ x, κ x * varpi s x ^ 2 ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T)) := by
    simpa [μ] using hAbsProd.integral_prod_left
  have hGE2 : Integrable (fun z : ℝ × GKEK.Phase d => ‖GE z‖ ^ 2) μ := by
    exact (memLp_two_iff_integrable_sq_norm hGEMem.aestronglyMeasurable).mp hGEMem
  have hGradRate : Integrable
      (fun s => ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T)) := by
    simpa [μ] using hGE2.integral_prod_left
  let D : ℝ → ℝ := fun s => γ * ε *
    (∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
    ∫ x, κ x * varpi s x ^ 2 ∂GKEK.gibbs U ε
  have hDInt : IntegrableOn D (Ioo 0 T) volume := by
    change Integrable D (volume.restrict (Ioo 0 T))
    exact (hGradRate.const_mul (γ * ε)).add hAbsRate
  have hDIoc : IntegrableOn D (Ioc 0 T) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hDInt
  have hnonnegD : ∀ s, 0 ≤ D s := by
    intro s
    dsimp [D]
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg hγ.le hε.le)
        (integral_nonneg fun x => sq_nonneg ‖GE (s, x)‖)
    · exact integral_nonneg fun x => mul_nonneg (hκ x).1 (sq_nonneg (varpi s x))
  have htMem : MemLp (varpi t) 2 (GKEK.gibbs U ε) := by
    apply hstrip.slice_L2 t
    exact ⟨ht, le_of_lt htT⟩
  have hTMem : MemLp (varpi T) 2 (GKEK.gibbs U ε) := by
    apply hstrip.slice_L2 T
    exact ⟨le_trans ht (le_of_lt htT), le_rfl⟩
  have hEnergy := hEnergyRaw t T ht htT le_rfl
  have hCostNonneg : 0 ≤ ∫ s in Ioc t T, D s ∂volume := by
    apply integral_nonneg_of_ae
    exact ae_of_all _ hnonnegD
  have hInitSq : 0 ≤ ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε :=
    integral_nonneg fun x => sq_nonneg (varpi t x)
  have hFinalSq : 0 ≤ ∫ x, varpi T x ^ 2 ∂GKEK.gibbs U ε :=
    integral_nonneg fun x => sq_nonneg (varpi T x)
  have hEnergySimplified :
      (1 / 2) * ∫ x, varpi T x ^ 2 ∂GKEK.gibbs U ε +
        ∫ s in Ioc t T, D s ∂volume =
      (1 / 2) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by
    simpa [D] using hEnergy
  have hFinalBound : ∫ x, varpi T x ^ 2 ∂GKEK.gibbs U ε ≤
      ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by
    linarith
  have hCostBound : ∫ s in Ioc t T, D s ∂volume ≤
      (1 / 2) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by
    linarith
  have hTimeSub : Ioo t T ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨lt_of_le_of_lt ht hs.1, hs.2⟩
  have hGradRateOpen : IntegrableOn
      (fun s => ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε) (Ioo t T) volume :=
    hGradRate.mono_measure (Measure.restrict_mono_set volume hTimeSub)
  have hAbsRateOpen : IntegrableOn
      (fun s => ∫ x, κ x * varpi s x ^ 2 ∂GKEK.gibbs U ε) (Ioo t T) volume :=
    hAbsRate.mono_measure (Measure.restrict_mono_set volume hTimeSub)
  have hGradRateIoc : IntegrableOn
      (fun s => ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε) (Ioc t T) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hGradRateOpen
  have hAbsRateIoc : IntegrableOn
      (fun s => ∫ x, κ x * varpi s x ^ 2 ∂GKEK.gibbs U ε) (Ioc t T) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hAbsRateOpen
  have hDOpenSub : IntegrableOn D (Ioo t T) volume := by
    change Integrable D (volume.restrict (Ioo t T))
    change Integrable D (volume.restrict (Ioo 0 T)) at hDInt
    exact hDInt.mono_measure (Measure.restrict_mono_set volume hTimeSub)
  have hDIocSub : IntegrableOn D (Ioc t T) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hDOpenSub
  have hGradCostBound : γ * ε *
      (∫ s in Ioc t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) ≤
        (1 / 2) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by
    have hpoint : ∀ s, γ * ε *
        (∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε) ≤ D s := by
      intro s
      dsimp [D]
      have hnonneg : 0 ≤ ∫ x, κ x * varpi s x ^ 2 ∂GKEK.gibbs U ε :=
        integral_nonneg fun x => mul_nonneg (hκ x).1 (sq_nonneg (varpi s x))
      linarith
    change Integrable _ (volume.restrict (Ioc t T)) at hGradRateIoc hDIocSub
    have hmono := integral_mono_ae (hGradRateIoc.const_mul (γ * ε)) hDIocSub
      (ae_of_all _ hpoint)
    have hmono' : γ * ε *
        (∫ s in Ioc t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) ≤
          ∫ s in Ioc t T, D s ∂volume := by
      simpa only [integral_const_mul] using hmono
    exact hmono'.trans hCostBound
  have hAbsCostBound :
      ∫ s in Ioc t T, (∫ x, κ x * varpi s x ^ 2 ∂GKEK.gibbs U ε) ∂volume ≤
        (1 / 2) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by
    have hpoint : ∀ s, (∫ x, κ x * varpi s x ^ 2 ∂GKEK.gibbs U ε) ≤ D s := by
      intro s
      dsimp [D]
      have hnonneg : 0 ≤ γ * ε *
          (∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε) :=
        mul_nonneg (mul_nonneg hγ.le hε.le)
          (integral_nonneg fun x => sq_nonneg ‖GE (s, x)‖)
      linarith
    change Integrable _ (volume.restrict (Ioc t T)) at hAbsRateIoc hDIocSub
    have hmono := integral_mono_ae hAbsRateIoc hDIocSub (ae_of_all _ hpoint)
    exact hmono.trans hCostBound
  have hInitNormSq : (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 =
      ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε :=
    by simpa [Real.norm_eq_abs, sq_abs] using
      absorbedDecayAverageEnergy_eLpNormSq (GKEK.gibbs U ε) (varpi t) htMem
  have hFinalNormBound : (eLpNorm (varpi T) 2 (GKEK.gibbs U ε)).toReal ^ 2 ≤
      (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 := by
    rw [show (eLpNorm (varpi T) 2 (GKEK.gibbs U ε)).toReal ^ 2 =
          ∫ x, varpi T x ^ 2 ∂GKEK.gibbs U ε by
          simpa [Real.norm_eq_abs, sq_abs] using
            absorbedDecayAverageEnergy_eLpNormSq (GKEK.gibbs U ε) (varpi T) hTMem,
      show (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 =
          ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε by
          simpa [Real.norm_eq_abs, sq_abs] using hInitNormSq]
    exact hFinalBound
  have hGradIntegralBound :
      ∫ s in Ioc t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume ≤
        (1 / (2 * γ * ε)) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by
    have hcoef : 0 < γ * ε := mul_pos hγ hε
    have hGradCostBound' :
        (∫ s in Ioc t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) *
          (γ * ε) ≤ (1 / 2) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by
      calc
        _ = γ * ε * (∫ s in Ioc t T,
            ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) := by ring
        _ ≤ _ := hGradCostBound
    have hdiv := (le_div_iff₀ hcoef).2 hGradCostBound'
    calc
      _ ≤ ((1 / 2) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε) / (γ * ε) := hdiv
      _ = (1 / (2 * γ * ε)) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by ring
  have hWLocInt := absorbedDecayAverageEnergy_phaseLocallyIntegrableOfLocallyMemLp
    isOpen_univ W hGWWeak.2.2.1
  have hWasm : AEStronglyMeasurable W volume := by
    simpa [Measure.restrict_univ] using hWLocInt.aestronglyMeasurable
  obtain ⟨M, hM, hWboundVol⟩ := absorbedDecayAverageEnergy_timeIntegralBound
    ht hτ (by rfl) (Function.uncurry varpi) hstrip.bounded
  have hWbound : ∀ᵐ x ∂volume, ‖W x‖ ≤ τ * M := by
    filter_upwards [hWboundVol] with x hx
    simpa [W, Function.uncurry] using hx
  have hWtopVol : MemLp W (⊤ : ℝ≥0∞) volume :=
    memLp_top_of_bound hWasm (τ * M) hWbound
  have hWmem : MemLp W 2 (GKEK.gibbs U ε) :=
    (hWtopVol.mono_measure hGibbsLe).mono_exponent (by norm_num)
  have hWeightedAverage := absorbedDecayAverageEnergy_weightedAverageBound
    (ν := GKEK.gibbs U ε) ht (by dsimp [T]; linarith) κ hκGibbs
    (fun x => (hκ x).1) varpi hUMem W hWmem (by intro x; rfl)
  have hGradAgreement := absorbedDecayAverageEnergy_weakGradientsAgree
    (isOpen_Ioo.prod isOpen_univ) hGEWeak hGuWeak
  have hStripMeasureLe : μ ≤
      volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    calc
      μ ≤ (volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) :=
        Measure.prod_mono le_rfl hGibbsLe
      _ = volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
        rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hGradAgreementμ : GE =ᵐ[μ] Gu := by
    exact (ae_mono hStripMeasureLe) hGradAgreement
  let μtGrad : Measure ℝ := volume.restrict (Ioo t T)
  let μtStrip : Measure (ℝ × GKEK.Phase d) := μtGrad.prod (GKEK.gibbs U ε)
  have hμtStripLe : μtStrip ≤ μ := by
    exact Measure.prod_mono (Measure.restrict_mono_set volume hTimeSub) le_rfl
  have hGu2 : Integrable (fun z : ℝ × GKEK.Phase d => ‖Gu z‖ ^ 2) μ := by
    exact (memLp_two_iff_integrable_sq_norm hGuMem.aestronglyMeasurable).mp hGuMem
  have hGE2Sub : Integrable (fun z : ℝ × GKEK.Phase d => ‖GE z‖ ^ 2) μtStrip :=
    hGE2.mono_measure hμtStripLe
  have hGu2Sub : Integrable (fun z : ℝ × GKEK.Phase d => ‖Gu z‖ ^ 2) μtStrip :=
    hGu2.mono_measure hμtStripLe
  have hGradSqEqSub :
      (fun z : ℝ × GKEK.Phase d => ‖GE z‖ ^ 2) =ᵐ[μtStrip]
        (fun z => ‖Gu z‖ ^ 2) := by
    filter_upwards [(ae_mono hμtStripLe hGradAgreementμ)] with z hz
    simp [hz]
  have hGradSqIntegralEq :
      ∫ z, ‖GE z‖ ^ 2 ∂μtStrip = ∫ z, ‖Gu z‖ ^ 2 ∂μtStrip :=
    integral_congr_ae hGradSqEqSub
  have hGuIccProd :
      ∫ s in Icc t T, ∫ x, ‖Gu (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume =
        ∫ z, ‖Gu z‖ ^ 2 ∂μtStrip := by
    have h := (integral_prod _ hGu2Sub).symm
    simpa [μtGrad, integral_Icc_eq_integral_Ioo] using h
  have hGEIccProd :
      ∫ s in Icc t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume =
        ∫ z, ‖GE z‖ ^ 2 ∂μtStrip := by
    have h := (integral_prod _ hGE2Sub).symm
    simpa [μtGrad, integral_Icc_eq_integral_Ioo] using h
  have hGEIccIoc :
      ∫ s in Icc t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume =
        ∫ s in Ioc t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume := by
    calc
      _ = ∫ s in Ioo t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume :=
        integral_Icc_eq_integral_Ioo
      _ = _ := setIntegral_congr_set Ioo_ae_eq_Ioc
  have hGradTimeEq :
      ∫ s in Icc t T, ∫ x, ‖Gu (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume =
        ∫ s in Ioc t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume := by
    calc
      _ = ∫ z, ‖Gu z‖ ^ 2 ∂μtStrip := hGuIccProd
      _ = ∫ z, ‖GE z‖ ^ 2 ∂μtStrip := hGradSqIntegralEq.symm
      _ = ∫ s in Icc t T, ∫ x, ‖GE (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume := hGEIccProd.symm
      _ = _ := hGEIccIoc
  have hGWIntegralBound :
      ∫ x, ‖GW x‖ ^ 2 ∂GKEK.gibbs U ε ≤
        τ * (1 / (2 * γ * ε) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε) := by
    have hlength : T - t = τ := by dsimp [T]; ring
    calc
      _ ≤ (T - t) * (∫ s in Icc t T, ∫ x, ‖Gu (s, x)‖ ^ 2
          ∂GKEK.gibbs U ε ∂volume) := hGWbound
      _ = τ * (∫ s in Ioc t T, ∫ x, ‖GE (s, x)‖ ^ 2
          ∂GKEK.gibbs U ε ∂volume) := by rw [hlength, hGradTimeEq]
      _ ≤ τ * (1 / (2 * γ * ε) * ∫ x, varpi t x ^ 2
          ∂GKEK.gibbs U ε) := by gcongr
  have hGWNormEq := absorbedDecayAverageEnergy_eLpNormSq
    (GKEK.gibbs U ε) GW hGWmem
  have hGWNormBound :
      (eLpNorm GW 2 (GKEK.gibbs U ε)).toReal ^ 2 ≤
        τ / (2 * γ * ε) * (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 := by
    rw [show (eLpNorm GW 2 (GKEK.gibbs U ε)).toReal ^ 2 =
          ∫ x, ‖GW x‖ ^ 2 ∂GKEK.gibbs U ε by exact hGWNormEq,
      show (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 =
          ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε by exact hInitNormSq]
    calc
      _ ≤ τ * (1 / (2 * γ * ε) * ∫ x, varpi t x ^ 2
          ∂GKEK.gibbs U ε) := hGWIntegralBound
      _ = τ / (2 * γ * ε) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by ring
  have hWeightedBound :
      ∫ x, κ x * W x ^ 2 ∂GKEK.gibbs U ε ≤
        τ / 2 * (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 := by
    have hlength : T - t = τ := by dsimp [T]; ring
    calc
      _ ≤ (T - t) * ∫ s in Ioc t T,
          ∫ x, κ x * varpi s x ^ 2 ∂GKEK.gibbs U ε ∂volume := hWeightedAverage
      _ = τ * ∫ s in Ioc t T,
          ∫ x, κ x * varpi s x ^ 2 ∂GKEK.gibbs U ε ∂volume := by rw [hlength]
      _ ≤ τ * ((1 / 2) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε) := by
        gcongr
      _ = τ / 2 * (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 := by
        rw [← hInitNormSq]
        ring
  have hκWasm : AEStronglyMeasurable (fun x => κ x * W x)
      (GKEK.gibbs U ε) := hκGibbs.aestronglyMeasurable.mul hWmem.aestronglyMeasurable
  have hκWbound : ∀ᵐ x ∂GKEK.gibbs U ε, ‖κ x * W x‖ ≤ 2 * ‖W x‖ := by
    filter_upwards [] with x
    have hκnorm : ‖κ x‖ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hκ x).1]
      exact (hκ x).2
    calc
      ‖κ x * W x‖ = ‖κ x‖ * ‖W x‖ := norm_mul _ _
      _ ≤ 2 * ‖W x‖ := mul_le_mul_of_nonneg_right hκnorm (norm_nonneg _)
  have hκWmem : MemLp (fun x => κ x * W x) 2 (GKEK.gibbs U ε) :=
    hWmem.of_le_mul hκWasm hκWbound
  have hRmem : MemLp r 2 (GKEK.gibbs U ε) := by
    have h := htMem.sub hTMem
    have h' := h.sub hκWmem
    change MemLp (fun x => varpi t x - varpi (t + τ) x - κ x * W x)
      2 (GKEK.gibbs U ε)
    exact h'
  have hRweakEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε W r := by
    simpa [r] using hEq
  have hκSqBound : ∀ x, κ x ^ 2 ≤ 2 * κ x := by
    intro x
    nlinarith [(hκ x).1, (hκ x).2]
  have hRpoint : ∀ x, r x ^ 2 ≤
      3 * (varpi t x ^ 2 + varpi T x ^ 2 + 2 * κ x * W x ^ 2) := by
    intro x
    have hthree :
        (varpi t x - varpi T x - κ x * W x) ^ 2 ≤
          3 * (varpi t x ^ 2 + varpi T x ^ 2 + (κ x * W x) ^ 2) := by
      nlinarith [sq_nonneg (varpi t x + κ x * W x),
        sq_nonneg (varpi t x + varpi T x),
        sq_nonneg (varpi T x - κ x * W x)]
    have hκWsq : (κ x * W x) ^ 2 ≤ 2 * κ x * W x ^ 2 := by
      calc
        _ = κ x ^ 2 * W x ^ 2 := by ring
        _ ≤ 2 * κ x * W x ^ 2 :=
          mul_le_mul_of_nonneg_right (hκSqBound x) (sq_nonneg (W x))
    have hthree' :
        3 * (varpi t x ^ 2 + varpi T x ^ 2 + (κ x * W x) ^ 2) ≤
          3 * (varpi t x ^ 2 + varpi T x ^ 2 + 2 * κ x * W x ^ 2) := by
      gcongr
    simpa [r, T] using hthree.trans hthree'
  have hR2Int : Integrable (fun x => r x ^ 2) (GKEK.gibbs U ε) := hRmem.integrable_sq
  have hT2Int : Integrable (fun x => varpi T x ^ 2) (GKEK.gibbs U ε) := hTMem.integrable_sq
  have hκW2Int : Integrable (fun x => κ x * W x ^ 2) (GKEK.gibbs U ε) := by
    exact MemLp.integrable_mul hκGibbs
      (memLp_one_iff_integrable.mpr hWmem.integrable_sq)
  have hRmajorInt : Integrable
      (fun x => 3 * (varpi t x ^ 2 + varpi T x ^ 2 + 2 * κ x * W x ^ 2))
      (GKEK.gibbs U ε) := by
    simpa [mul_assoc] using
      (((htMem.integrable_sq).add hT2Int).add (hκW2Int.const_mul 2)).const_mul 3
  have hRIntegralBound :
      ∫ x, r x ^ 2 ∂GKEK.gibbs U ε ≤
        6 * (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 +
          6 * ∫ x, κ x * W x ^ 2 ∂GKEK.gibbs U ε := by
    have hmono := integral_mono_ae hR2Int hRmajorInt (ae_of_all _ hRpoint)
    have hmajorEq :
        ∫ x, 3 * (varpi t x ^ 2 + varpi T x ^ 2 + 2 * κ x * W x ^ 2)
          ∂GKEK.gibbs U ε =
        3 * (∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε +
          ∫ x, varpi T x ^ 2 ∂GKEK.gibbs U ε +
          2 * ∫ x, κ x * W x ^ 2 ∂GKEK.gibbs U ε) := by
      calc
        _ = 3 * ∫ x, varpi t x ^ 2 + varpi T x ^ 2 + 2 * κ x * W x ^ 2
            ∂GKEK.gibbs U ε := integral_const_mul _ _
        _ = 3 * (∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε +
            ∫ x, varpi T x ^ 2 ∂GKEK.gibbs U ε +
            ∫ x, 2 * κ x * W x ^ 2 ∂GKEK.gibbs U ε) := by
          have hAB : Integrable
              (fun x => varpi t x ^ 2 + varpi T x ^ 2) (GKEK.gibbs U ε) :=
            (htMem.integrable_sq).add hT2Int
          have hC : Integrable (fun x => 2 * κ x * W x ^ 2)
              (GKEK.gibbs U ε) := by
            simpa [mul_assoc] using hκW2Int.const_mul 2
          rw [integral_add hAB hC, integral_add (htMem.integrable_sq) hT2Int]
        _ = _ := by
          have hCInt :
              ∫ x, 2 * κ x * W x ^ 2 ∂GKEK.gibbs U ε =
                2 * ∫ x, κ x * W x ^ 2 ∂GKEK.gibbs U ε := by
            calc
              _ = ∫ x, 2 * (κ x * W x ^ 2) ∂GKEK.gibbs U ε := by
                congr 1
                funext x
                ring
              _ = _ := integral_const_mul _ _
          rw [hCInt]
    have hFinal := hFinalBound
    rw [hmajorEq] at hmono
    rw [hInitNormSq]
    nlinarith
  have hRNormEq := absorbedDecayAverageEnergy_eLpNormSq
    (GKEK.gibbs U ε) r hRmem
  have hRNormBound :
      (eLpNorm r 2 (GKEK.gibbs U ε)).toReal ^ 2 ≤
        (6 + 3 * τ) * (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 := by
    rw [show (eLpNorm r 2 (GKEK.gibbs U ε)).toReal ^ 2 =
          ∫ x, r x ^ 2 ∂GKEK.gibbs U ε by
          simpa [Real.norm_eq_abs, sq_abs] using hRNormEq,
      show (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2 =
          ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε by exact hInitNormSq]
    rw [hInitNormSq] at hRIntegralBound
    calc
      _ ≤ 6 * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε +
          6 * ∫ x, κ x * W x ^ 2 ∂GKEK.gibbs U ε := hRIntegralBound
      _ ≤ 6 * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε +
          6 * (τ / 2 * (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ^ 2) := by
        gcongr
      _ = (6 + 3 * τ) * ∫ x, varpi t x ^ 2 ∂GKEK.gibbs U ε := by
        rw [hInitNormSq]
        ring
  refine ⟨hWmem, hRmem, ⟨GW, hGWmem, ?_, hRweakEq, hGWNormBound,
    hWeightedBound, hRNormBound⟩⟩
  simpa [W, T] using hGWWeak

end GKEK.Internal.Wells

end
