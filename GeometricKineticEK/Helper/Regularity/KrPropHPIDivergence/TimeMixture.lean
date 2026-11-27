/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.DriftPath
import Mathlib

/-! # Time mixture estimate for the HPI divergence bound -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem hpiTimeMixLIntegralBound (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (H : ℝ → ℝ) (hH : Continuous H) :
    (∫⁻ t in Set.Ioc (-1 : ℝ) (-η),
      ∫⁻ s in Set.Ioc (-3 : ℝ) (-2),
        ∫⁻ τ in Set.Icc (0 : ℝ) 1,
          (Set.indicator (Set.Icc (-3 : ℝ) (-η)) (ENNReal.ofReal ∘ H))
            (τ * t + (1 - τ) * s) ∂volume ∂volume ∂volume) ≤
      ENNReal.ofReal 2 *
        (∫⁻ σ in Set.Icc (-3 : ℝ) (-η), ENNReal.ofReal (H σ) ∂volume) := by
  let T : Set ℝ := Set.Ioc (-1 : ℝ) (-η)
  let S : Set ℝ := Set.Ioc (-3 : ℝ) (-2)
  let R : Set ℝ := Set.Icc (0 : ℝ) 1
  let Hbox : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (-3 : ℝ) (-η)) (ENNReal.ofReal ∘ H)
  let F : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun z => Hbox (z.2.2 * z.1 + (1 - z.2.2) * z.2.1)
  have hHbox : Measurable Hbox := by
    exact (ENNReal.measurable_ofReal.comp hH.measurable).indicator measurableSet_Icc
  have hF : Measurable F := by
    dsimp [F]
    exact hHbox.comp (by fun_prop)
  have hHboxWindow :
      (∫⁻ σ in Set.Ioo (-4 : ℝ) (-η / 2), Hbox σ ∂volume) =
        ∫⁻ σ in Set.Icc (-3 : ℝ) (-η), ENNReal.ofReal (H σ) ∂volume := by
    have hsub : Set.Icc (-3 : ℝ) (-η) ⊆ Set.Ioo (-4 : ℝ) (-η / 2) := by
      intro σ hσ
      simp only [Set.mem_Icc, Set.mem_Ioo] at hσ ⊢
      constructor <;> linarith [hη, hη1]
    rw [show Hbox = Set.indicator (Set.Icc (-3 : ℝ) (-η)) (ENNReal.ofReal ∘ H) from rfl]
    rw [MeasureTheory.setLIntegral_indicator measurableSet_Icc]
    rw [Set.inter_eq_left.mpr hsub]
    rfl
  have hmix (t s τ : ℝ) (ht : t ∈ T) (hs : s ∈ S) (hτ : τ ∈ R) :
      τ * t + (1 - τ) * s ∈ Set.Icc (-3 : ℝ) (-η) := by
    have ht' : -3 ≤ t ∧ t ≤ -η := by
      dsimp [T] at ht
      constructor <;> simp only [Set.mem_Ioc] at ht <;> linarith [hη1]
    have hs' : -3 ≤ s ∧ s ≤ -η := by
      dsimp [S] at hs
      simp only [Set.mem_Ioc] at hs
      constructor <;> linarith [hη1]
    have hτ' : 0 ≤ τ ∧ τ ≤ 1 := by
      dsimp [R] at hτ
      simpa only [Set.mem_Icc] using hτ
    have h1τ : 0 ≤ 1 - τ := by linarith
    constructor
    · calc
        -3 = τ * (-3) + (1 - τ) * (-3) := by ring
        _ ≤ τ * t + (1 - τ) * s := by
          exact add_le_add (mul_le_mul_of_nonneg_left ht'.1 hτ'.1)
            (mul_le_mul_of_nonneg_left hs'.1 h1τ)
    · calc
        τ * t + (1 - τ) * s ≤ τ * (-η) + (1 - τ) * (-η) := by
          exact add_le_add (mul_le_mul_of_nonneg_left ht'.2 hτ'.1)
            (mul_le_mul_of_nonneg_left hs'.2 h1τ)
        _ = -η := by ring
  have hswapST (t : ℝ) :
      (∫⁻ s in S, ∫⁻ τ in R, F (t, (s, τ)) ∂volume ∂volume) =
        ∫⁻ τ in R, ∫⁻ s in S, F (t, (s, τ)) ∂volume ∂volume := by
    have hjoint : Measurable (Function.uncurry (fun s τ => F (t, (s, τ)))) := by
      change Measurable (fun z : ℝ × ℝ => F (t, z))
      exact hF.comp (by fun_prop)
    exact MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict S) (ν := volume.restrict R) hjoint.aemeasurable
  let G : ℝ × ℝ → ℝ≥0∞ := fun z => ∫⁻ s in S, F (z.1, (s, z.2)) ∂volume
  have hG : Measurable G := by
    have hjoint : Measurable (Function.uncurry (fun (z : ℝ × ℝ) s => F (z.1, (s, z.2)))) := by
      change Measurable (fun z : (ℝ × ℝ) × ℝ => F (z.1.1, (z.2, z.1.2)))
      exact hF.comp (by fun_prop)
    exact hjoint.lintegral_prod_right
  have hswapTR :
      (∫⁻ t in T, ∫⁻ τ in R, G (t, τ) ∂volume ∂volume) =
        ∫⁻ τ in R, ∫⁻ t in T, G (t, τ) ∂volume ∂volume :=
    MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict T) (ν := volume.restrict R) hG.aemeasurable
  have hswapTS (τ : ℝ) :
      (∫⁻ t in T, ∫⁻ s in S, F (t, (s, τ)) ∂volume ∂volume) =
        ∫⁻ s in S, ∫⁻ t in T, F (t, (s, τ)) ∂volume ∂volume := by
    have hjoint : Measurable (Function.uncurry (fun t s => F (t, (s, τ)))) := by
      change Measurable (fun z : ℝ × ℝ => F (z.1, (z.2, τ)))
      exact hF.comp (by fun_prop)
    exact MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict T) (ν := volume.restrict S) hjoint.aemeasurable
  calc
    (∫⁻ t in T, ∫⁻ s in S, ∫⁻ τ in R,
      Hbox (τ * t + (1 - τ) * s) ∂volume ∂volume ∂volume) =
        ∫⁻ t in T, ∫⁻ s in S, ∫⁻ τ in R, F (t, (s, τ)) ∂volume ∂volume ∂volume := by
          rfl
    _ = ∫⁻ t in T, ∫⁻ τ in R, G (t, τ) ∂volume ∂volume := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simpa [G] using (hswapST t)
    _ = ∫⁻ τ in R, ∫⁻ t in T, G (t, τ) ∂volume ∂volume := hswapTR
    _ = ∫⁻ τ in R, ∫⁻ s in S, ∫⁻ t in T, F (t, (s, τ)) ∂volume ∂volume ∂volume := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          simpa [G] using hswapTS τ
    _ ≤ ∫⁻ τ in R,
          ENNReal.ofReal 2 *
            (∫⁻ σ in Set.Icc (-3 : ℝ) (-η), ENNReal.ofReal (H σ) ∂volume) ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := by simpa [R] using hτ
          have htime := GKEK.Internal.Regularity.hpiDriftTimeLIntegral η τ hη hτ'.1 hτ'.2
            Hbox hHbox
          have heq (s t : ℝ) :
              Hbox (τ * t + (1 - τ) * s) = Hbox (s + τ * (t - s)) := by
            congr 1
            ring
          calc
            (∫⁻ s in S, ∫⁻ t in T, F (t, (s, τ)) ∂volume ∂volume) =
                ∫⁻ s in S, ∫⁻ t in T, Hbox (s + τ * (t - s)) ∂volume ∂volume := by
                  apply lintegral_congr_ae
                  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                  apply lintegral_congr_ae
                  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
                  simp [F, heq]
            _ ≤ ENNReal.ofReal 2 *
                (∫⁻ σ in Set.Ioo (-4 : ℝ) (-η / 2), Hbox σ ∂volume) := htime
            _ = ENNReal.ofReal 2 *
                (∫⁻ σ in Set.Icc (-3 : ℝ) (-η), ENNReal.ofReal (H σ) ∂volume) := by
                  rw [hHboxWindow]
    _ = ENNReal.ofReal 2 *
          (∫⁻ σ in Set.Icc (-3 : ℝ) (-η), ENNReal.ofReal (H σ) ∂volume) := by
          rw [lintegral_const]
          simp [R, Real.volume_Icc]

/-- The divergence step in the proof of the kinetic Poincaré inequality with error. The time mixture
is controlled by the time-only drift estimate after Tonelli reorders the nonnegative integrals. -/
theorem hpi_integral_time_mix_le (η : ℝ) (hη : 0 < η) (H : ℝ → ℝ)
    (hH : Continuous H)
    (hH₀ : ∀ σ ∈ Set.Icc (-3 : ℝ) (-η), 0 ≤ H σ) :
    (∫ t in Set.Ioc (-1 : ℝ) (-η),
      ∫ s in Set.Ioc (-3 : ℝ) (-2),
        ∫ τ in Set.Icc (0 : ℝ) 1, H (τ * t + (1 - τ) * s) ∂volume ∂volume ∂volume) ≤
      2 * ∫ σ in Set.Icc (-3 : ℝ) (-η), H σ ∂volume := by
  by_cases hη1 : η < 1
  · let T : Set ℝ := Set.Ioc (-1 : ℝ) (-η)
    let S : Set ℝ := Set.Ioc (-3 : ℝ) (-2)
    let R : Set ℝ := Set.Icc (0 : ℝ) 1
    let Hbox : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (-3 : ℝ) (-η)) (ENNReal.ofReal ∘ H)
    let F : ℝ × (ℝ × ℝ) → ℝ := fun z => H (z.2.2 * z.1 + (1 - z.2.2) * z.2.1)
    let Fbox : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun z => Hbox (z.2.2 * z.1 + (1 - z.2.2) * z.2.1)
    let μT : Measure ℝ := volume.restrict T
    let μS : Measure ℝ := volume.restrict S
    let μR : Measure ℝ := volume.restrict R
    let μ : Measure (ℝ × (ℝ × ℝ)) := μT.prod (μS.prod μR)
    let D : Set (ℝ × (ℝ × ℝ)) := T ×ˢ (S ×ˢ R)
    let K : Set (ℝ × (ℝ × ℝ)) :=
      Set.Icc (-1 : ℝ) (-η) ×ˢ (Set.Icc (-3 : ℝ) (-2) ×ˢ Set.Icc (0 : ℝ) 1)
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hDK : D ⊆ K := by
      rintro ⟨t, s, τ⟩ ⟨ht, hs, hτ⟩
      exact ⟨⟨le_of_lt ht.1, ht.2⟩, ⟨⟨le_of_lt hs.1, hs.2⟩, hτ⟩⟩
    have hFcont : Continuous F := by
      dsimp [F]
      fun_prop
    have hFint : Integrable F μ := by
      change Integrable F ((volume.restrict T).prod ((volume.restrict S).prod (volume.restrict R)))
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact (hFcont.continuousOn.integrableOn_compact hK).mono_set hDK
    have hFsec (t : ℝ) : Integrable (fun u : ℝ × ℝ => F (t, u)) (μS.prod μR) := by
      change Integrable (fun u : ℝ × ℝ => F (t, u)) ((volume.restrict S).prod (volume.restrict R))
      rw [Measure.prod_restrict]
      have hK' : IsCompact (Set.Icc (-3 : ℝ) (-2) ×ˢ Set.Icc (0 : ℝ) 1) :=
        isCompact_Icc.prod isCompact_Icc
      have hSK : S ×ˢ R ⊆ Set.Icc (-3 : ℝ) (-2) ×ˢ Set.Icc (0 : ℝ) 1 := by
        rintro ⟨s, τ⟩ ⟨hs, hτ⟩
        exact ⟨⟨le_of_lt hs.1, hs.2⟩, hτ⟩
      have hcont : Continuous (fun u : ℝ × ℝ => F (t, u)) := by
        exact hFcont.comp (continuous_const.prodMk continuous_id)
      exact (hcont.continuousOn.integrableOn_compact hK').mono_set hSK
    have hrealProd :
        (∫ t in T, ∫ s in S, ∫ τ in R, F (t, (s, τ)) ∂volume ∂volume ∂volume) =
          ∫ z, F z ∂μ := by
      calc
        _ = ∫ t, ∫ u, F (t, u) ∂(μS.prod μR) ∂μT := by
          apply integral_congr_ae
          filter_upwards with t
          symm
          exact integral_prod (fun u : ℝ × ℝ => F (t, u)) (hFsec t)
        _ = ∫ z, F z ∂μ := (integral_prod F hFint).symm
    have hμ : μ = (volume.prod (volume.prod volume)).restrict D := by
      dsimp [μ, μT, μS, μR, D]
      rw [Measure.prod_restrict, Measure.prod_restrict]
    have hMixRange (t s τ : ℝ) (ht : t ∈ T) (hs : s ∈ S) (hτ : τ ∈ R) :
        τ * t + (1 - τ) * s ∈ Set.Icc (-3 : ℝ) (-η) := by
      have ht' : -3 ≤ t ∧ t ≤ -η := by
        simp only [T, Set.mem_Ioc] at ht ⊢
        constructor <;> linarith [hη1]
      have hs' : -3 ≤ s ∧ s ≤ -η := by
        simp only [S, Set.mem_Ioc] at hs ⊢
        constructor <;> linarith [hη1]
      have hτ' : 0 ≤ τ ∧ τ ≤ 1 := by simpa [R, Set.mem_Icc] using hτ
      have h1τ : 0 ≤ 1 - τ := by linarith
      constructor
      · calc
          -3 = τ * (-3) + (1 - τ) * (-3) := by ring
          _ ≤ τ * t + (1 - τ) * s := by
            exact add_le_add (mul_le_mul_of_nonneg_left ht'.1 hτ'.1)
              (mul_le_mul_of_nonneg_left hs'.1 h1τ)
      · calc
          τ * t + (1 - τ) * s ≤ τ * (-η) + (1 - τ) * (-η) := by
            exact add_le_add (mul_le_mul_of_nonneg_left ht'.2 hτ'.1)
              (mul_le_mul_of_nonneg_left hs'.2 h1τ)
          _ = -η := by ring
    have hFnonneg : 0 ≤ᵐ[μ] F := by
      rw [hμ]
      filter_upwards [ae_restrict_mem (by
        dsimp [D, T, S, R]
        measurability)] with z hz
      rcases z with ⟨t, s, τ⟩
      rcases hz with ⟨ht, hs, hτ⟩
      exact hH₀ _ (hMixRange t s τ (by simpa [T] using ht)
        (by simpa [S] using hs) (by simpa [R] using hτ))
    have hFboxMeas : Measurable Fbox := by
      exact ((ENNReal.measurable_ofReal.comp hH.measurable).indicator measurableSet_Icc).comp
        (by fun_prop)
    have hFboxEq : (fun z => ENNReal.ofReal (F z)) =ᵐ[μ] Fbox := by
      rw [hμ]
      filter_upwards [ae_restrict_mem (by
        dsimp [D, T, S, R]
        measurability)] with z hz
      rcases z with ⟨t, s, τ⟩
      rcases hz with ⟨ht, hs, hτ⟩
      simp [F, Fbox, Hbox, hMixRange t s τ (by simpa [T] using ht)
        (by simpa [S] using hs) (by simpa [R] using hτ)]
    have hLbound := hpiTimeMixLIntegralBound η hη hη1 H hH
    have hLbound' :
        (∫⁻ t in T, ∫⁻ s in S, ∫⁻ τ in R, Fbox (t, (s, τ))
          ∂volume ∂volume ∂volume) ≤
          ENNReal.ofReal 2 *
            (∫⁻ σ in Set.Icc (-3 : ℝ) (-η), ENNReal.ofReal (H σ) ∂volume) := by
      simpa [Hbox, Fbox] using hLbound
    have hboxProd :
        (∫⁻ t in T, ∫⁻ s in S, ∫⁻ τ in R, Fbox (t, (s, τ)) ∂volume ∂volume ∂volume) =
          ∫⁻ z, Fbox z ∂μ := by
      calc
        _ = ∫⁻ t, ∫⁻ u, Fbox (t, u) ∂(μS.prod μR) ∂μT := by
          apply lintegral_congr_ae
          filter_upwards with t
          symm
          exact lintegral_prod (fun u : ℝ × ℝ => Fbox (t, u))
            ((hFboxMeas.comp (by fun_prop)).aemeasurable)
        _ = ∫⁻ z, Fbox z ∂μ := (lintegral_prod Fbox hFboxMeas.aemeasurable).symm
    have hTarget :
        (∫ t in T, ∫ s in S, ∫ τ in R, F (t, (s, τ)) ∂volume ∂volume ∂volume) =
          ((∫⁻ t in T, ∫⁻ s in S, ∫⁻ τ in R, Fbox (t, (s, τ))
              ∂volume ∂volume ∂volume).toReal) := by
      calc
        _ = ∫ z, F z ∂μ := hrealProd
        _ = (∫⁻ z, ENNReal.ofReal (F z) ∂μ).toReal :=
          MeasureTheory.integral_eq_lintegral_of_nonneg_ae hFnonneg hFint.aestronglyMeasurable
        _ = (∫⁻ z, Fbox z ∂μ).toReal :=
          congrArg ENNReal.toReal (MeasureTheory.lintegral_congr_ae hFboxEq)
        _ = (∫⁻ t in T, ∫⁻ s in S, ∫⁻ τ in R,
              Fbox (t, (s, τ)) ∂volume ∂volume ∂volume).toReal :=
          congrArg ENNReal.toReal hboxProd.symm
    have hLfinite :
        (∫⁻ σ in Set.Icc (-3 : ℝ) (-η), ENNReal.ofReal (H σ) ∂volume) ≠ ∞ := by
      have hInt : IntegrableOn H (Set.Icc (-3 : ℝ) (-η)) volume :=
        hH.continuousOn.integrableOn_compact isCompact_Icc
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-3 : ℝ) (-η))] H := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
        exact hH₀ σ hσ
      exact (lintegral_ofReal_ne_top_iff_integrable hInt.aestronglyMeasurable hnn).2 hInt
    have hRfinite :
        (ENNReal.ofReal 2 *
          ∫⁻ σ in Set.Icc (-3 : ℝ) (-η), ENNReal.ofReal (H σ) ∂volume) ≠ ∞ := by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLfinite
    have hRealBound :
        (∫ t in T, ∫ s in S, ∫ τ in R, F (t, (s, τ)) ∂volume ∂volume ∂volume) ≤
          2 * ∫ σ in Set.Icc (-3 : ℝ) (-η), H σ ∂volume := by
      calc
        _ = (∫⁻ t in T, ∫⁻ s in S, ∫⁻ τ in R, Fbox (t, (s, τ))
              ∂volume ∂volume ∂volume).toReal := hTarget
        _ ≤ (ENNReal.ofReal 2 *
              ∫⁻ σ in Set.Icc (-3 : ℝ) (-η), ENNReal.ofReal (H σ) ∂volume).toReal :=
            ENNReal.toReal_mono hRfinite hLbound'
        _ = 2 * ∫ σ in Set.Icc (-3 : ℝ) (-η), H σ ∂volume := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (2 : ℝ))]
          congr 1
          symm
          have hInt : IntegrableOn H (Set.Icc (-3 : ℝ) (-η)) volume :=
            hH.continuousOn.integrableOn_compact isCompact_Icc
          have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-3 : ℝ) (-η))] H := by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
            exact hH₀ σ hσ
          change (∫ σ, H σ ∂(volume.restrict (Set.Icc (-3 : ℝ) (-η)))) = _
          exact MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn hInt.aestronglyMeasurable
    simpa [T, S, R, F] using hRealBound
  · have hT : Set.Ioc (-1 : ℝ) (-η) = ∅ :=
      Set.Ioc_eq_empty_of_le (by linarith)
    rw [hT]
    simp only [setIntegral_empty]
    apply mul_nonneg (by norm_num)
    exact setIntegral_nonneg measurableSet_Icc hH₀

end GKEK.Internal.Regularity

end
