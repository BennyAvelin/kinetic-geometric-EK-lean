/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Assembly reciprocal cusp force integral

Identify the extended reciprocal at zeros and recover the ordinary reciprocal integral from
finiteness of the extended integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Assembly

private theorem cuspForceReciprocalAtNonnegative (x : ℝ) (hx : 0 ≤ x) :
    (if x = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal ((Real.sqrt x)⁻¹)) =
      (ENNReal.ofReal (Real.sqrt x))⁻¹ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hif : (if x = 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal ((Real.sqrt x)⁻¹)) = ENNReal.ofReal ((Real.sqrt x)⁻¹) := by
      simp [hx0]
    rw [hif, ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.mpr hxpos)]

private theorem cuspForceReciprocalFiniteConsequences
    (g : ℝ → ℝ) (a₁ σ : ℝ) (_ha : 0 < a₁)
    (_hσ : σ ∈ ({-1, 1} : Set ℝ)) (hconvex : ConvexOn ℝ Set.univ g)
    (hg : ∀ t ∈ Set.Ioc (0 : ℝ) a₁, 0 ≤ g (σ * t)) :
    ∀ _hint : (∫⁻ t in Set.Ioc (0 : ℝ) a₁,
        (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹ ∂volume) < (⊤ : ℝ≥0∞),
      Integrable (fun t : ℝ => (Real.sqrt (g (σ * t)))⁻¹)
        (volume.restrict (Set.Ioc (0 : ℝ) a₁)) ∧
      volume {t | t ∈ Set.Ioc (0 : ℝ) a₁ ∧ g (σ * t) = 0} = 0 ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) a₁)),
        ENNReal.ofReal ((Real.sqrt (g (σ * t)))⁻¹) =
          (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹) ∧
      (∫ t in Set.Ioc (0 : ℝ) a₁, (Real.sqrt (g (σ * t)))⁻¹ ∂volume) =
        (∫⁻ t in Set.Ioc (0 : ℝ) a₁,
          (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹ ∂volume).toReal := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) a₁)
  let F : ℝ → ℝ≥0∞ := fun t => (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹
  let f : ℝ → ℝ := fun t => (Real.sqrt (g (σ * t)))⁻¹
  have hgcont : Continuous g := continuousOn_univ.mp (hconvex.continuousOn isOpen_univ)
  have hcont : Continuous (fun t : ℝ => g (σ * t)) :=
    hgcont.comp (continuous_const.mul continuous_id)
  have hFmeas : Measurable F := by
    dsimp [F]
    fun_prop
  have hfmeas : Measurable f := by
    dsimp [f]
    exact (Real.continuous_sqrt.comp hcont).measurable.inv
  have hzeroSetOn :
      {t : ℝ | g (σ * t) = 0} ∩ Set.Ioc (0 : ℝ) a₁ =
        {t | F t = (⊤ : ℝ≥0∞)} ∩ Set.Ioc (0 : ℝ) a₁ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzero, ht⟩
      constructor
      · have hroot : Real.sqrt (g (σ * t)) = 0 :=
          (Real.sqrt_eq_zero (hg t ht)).2 hzero
        simp [F, hroot]
      · exact ht
    · rintro ⟨hF, ht⟩
      constructor
      · have hroot_le : Real.sqrt (g (σ * t)) ≤ 0 := by
          change (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹ = ⊤ at hF
          rw [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero] at hF
          exact hF
        have hroot : Real.sqrt (g (σ * t)) = 0 :=
          le_antisymm hroot_le (Real.sqrt_nonneg _)
        exact (Real.sqrt_eq_zero (hg t ht)).1 hroot
      · exact ht
  have hFtopMeas : MeasurableSet {t : ℝ | F t = (⊤ : ℝ≥0∞)} :=
    (isClosed_singleton (x := (⊤ : ℝ≥0∞))).measurableSet.preimage hFmeas
  have hzeroMeas : MeasurableSet {t : ℝ | g (σ * t) = 0} :=
    (isClosed_singleton (x := (0 : ℝ))).measurableSet.preimage hcont.measurable
  have hzeroμ (hint : (∫⁻ t in Set.Ioc (0 : ℝ) a₁, F t ∂volume) < (⊤ : ℝ≥0∞)) :
      μ {t | g (σ * t) = 0} = 0 := by
    have htop : μ {t | F t = (⊤ : ℝ≥0∞)} = 0 := by
      apply measure_eq_top_of_lintegral_ne_top hFmeas.aemeasurable
      simpa [μ, F] using hint.ne
    calc
      μ {t | g (σ * t) = 0} = volume ({t | g (σ * t) = 0} ∩ Set.Ioc (0 : ℝ) a₁) := by
        rw [show μ = volume.restrict (Set.Ioc (0 : ℝ) a₁) from rfl,
          Measure.restrict_apply hzeroMeas]
      _ = volume ({t | F t = (⊤ : ℝ≥0∞)} ∩ Set.Ioc (0 : ℝ) a₁) :=
        congrArg volume hzeroSetOn
      _ = μ {t | F t = (⊤ : ℝ≥0∞)} := by
        rw [show μ = volume.restrict (Set.Ioc (0 : ℝ) a₁) from rfl,
          Measure.restrict_apply hFtopMeas]
      _ = 0 := htop
  have hzeroVolume (hint : (∫⁻ t in Set.Ioc (0 : ℝ) a₁, F t ∂volume) < (⊤ : ℝ≥0∞)) :
      volume {t | t ∈ Set.Ioc (0 : ℝ) a₁ ∧ g (σ * t) = 0} = 0 := by
    have hzero := hzeroμ hint
    rw [show μ = volume.restrict (Set.Ioc (0 : ℝ) a₁) from rfl,
      Measure.restrict_apply hzeroMeas] at hzero
    have hset : {t : ℝ | t ∈ Set.Ioc (0 : ℝ) a₁ ∧ g (σ * t) = 0} =
        {t | g (σ * t) = 0} ∩ Set.Ioc (0 : ℝ) a₁ := by
      ext t
      simp [and_comm]
    rw [hset]
    exact hzero
  have hnonzero (hint : (∫⁻ t in Set.Ioc (0 : ℝ) a₁, F t ∂volume) < (⊤ : ℝ≥0∞)) :
      ∀ᵐ t ∂μ, g (σ * t) ≠ 0 := by
    rw [ae_iff]
    simpa [μ] using hzeroμ hint
  have hrecipAE (hint : (∫⁻ t in Set.Ioc (0 : ℝ) a₁, F t ∂volume) < (⊤ : ℝ≥0∞)) :
      ∀ᵐ t ∂μ, ENNReal.ofReal (f t) = F t := by
    have hmem : ∀ᵐ t ∂μ, t ∈ Set.Ioc (0 : ℝ) a₁ := by
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem, hnonzero hint] with t ht ht0
    dsimp [f, F]
    simpa [ht0] using cuspForceReciprocalAtNonnegative _ (hg t ht)
  have hfiniteOfReal (hint : (∫⁻ t in Set.Ioc (0 : ℝ) a₁, F t ∂volume) < (⊤ : ℝ≥0∞)) :
      (∫⁻ t, ENNReal.ofReal (f t) ∂μ) ≠ ⊤ := by
    rw [lintegral_congr_ae (hrecipAE hint)]
    simpa [μ, F] using hint.ne
  have hfNonneg : 0 ≤ᵐ[μ] f := by
    filter_upwards with t
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  intro hint
  refine ⟨?_, hzeroVolume hint, ?_, ?_⟩
  · apply (lintegral_ofReal_ne_top_iff_integrable hfmeas.aestronglyMeasurable hfNonneg).mp
    exact hfiniteOfReal hint
  · exact hrecipAE hint
  · have hlin : (∫⁻ t, ENNReal.ofReal (f t) ∂μ) = ∫⁻ t, F t ∂μ :=
      lintegral_congr_ae (hrecipAE hint)
    rw [integral_eq_lintegral_of_nonneg_ae hfNonneg hfmeas.aestronglyMeasurable, hlin]

/-- **The reciprocal cusp sharpness integral at zeros.** At zeros the ENNReal reciprocal is
infinite; if its integral is finite, the real reciprocal is integrable and has the same integral.
This records the cusp force conversion from the frozen cusp theorem. -/
theorem cuspForceIntegral (g : ℝ → ℝ) (a₁ : ℝ) (σ : ℝ) (ha : 0 < a₁)
    (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hconvex : ConvexOn ℝ Set.univ g)
    (hg : ∀ t ∈ Set.Ioc (0 : ℝ) a₁, 0 ≤ g (σ * t)) :
    (∀ t ∈ Set.Ioc (0 : ℝ) a₁,
      (if g (σ * t) = 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal ((Real.sqrt (g (σ * t)))⁻¹)) =
          (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹) ∧
    volume ({a₁} : Set ℝ) = 0 ∧
    (∫⁻ t in Set.Ioc (0 : ℝ) a₁,
      (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹ ∂volume) =
      ∫⁻ t in Set.Ioo (0 : ℝ) a₁,
        (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹ ∂volume ∧
    (∀ _hint : (∫⁻ t in Set.Ioc (0 : ℝ) a₁,
        (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹ ∂volume) < (⊤ : ℝ≥0∞),
      Integrable (fun t : ℝ => (Real.sqrt (g (σ * t)))⁻¹)
        (volume.restrict (Set.Ioc (0 : ℝ) a₁)) ∧
      volume {t | t ∈ Set.Ioc (0 : ℝ) a₁ ∧ g (σ * t) = 0} = 0 ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) a₁)),
        ENNReal.ofReal ((Real.sqrt (g (σ * t)))⁻¹) =
          (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹) ∧
      (∫ t in Set.Ioc (0 : ℝ) a₁, (Real.sqrt (g (σ * t)))⁻¹ ∂volume) =
        (∫⁻ t in Set.Ioc (0 : ℝ) a₁,
          (ENNReal.ofReal (Real.sqrt (g (σ * t))))⁻¹ ∂volume).toReal) := by
  refine ⟨?_, Real.volume_singleton, ?_, ?_⟩
  · intro t ht
    exact cuspForceReciprocalAtNonnegative _ (hg t ht)
  · exact setLIntegral_congr (Ioo_ae_eq_Ioc' (μ := volume) Real.volume_singleton).symm
  · exact cuspForceReciprocalFiniteConsequences g a₁ σ ha hσ hconvex hg

end GKEK.Internal.Assembly
