/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity

/-!
# Splitting the localized kinetic energy source integral
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticLocalizedEnergy_integral_eq_setIntegral_of_eq_zero_off
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (f : X → E)
    (hf : ∀ x ∉ S, f x = 0) :
    (∫ x, f x ∂μ) = ∫ x in S, f x ∂μ := by
  calc
    (∫ x, f x ∂μ) = ∫ x, S.indicator f x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, hf x hx]
    _ = ∫ x in S, f x ∂μ := integral_indicator hS

private theorem kineticLocalizedEnergy_integral_gibbs_density_on_compact
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (hε : 0 < ε) (S : Set (GKEK.Phase d)) (hS : IsCompact S)
    (f : GKEK.Phase d → ℝ) :
    (∫ x in S, f x ∂GKEK.gibbs U ε) =
      ∫ x in S, GKEK.gibbsDensity U ε x * f x ∂volume := by
  let ρ : GKEK.Phase d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hphase :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseDensityOnCompact
      U ε hε Set.univ (hU.continuousOn.mono (Set.subset_univ _)) S hS (Set.subset_univ _)
  have hρae : AEMeasurable ρ (volume.restrict S) := by
    simpa [ρ] using hphase.1
  have hmeasure : (GKEK.gibbs U ε).restrict S =
      (volume.restrict S).withDensity ρ := by
    simpa [ρ] using hphase.2
  change (∫ x, f x ∂(GKEK.gibbs U ε).restrict S) = _
  rw [hmeasure, integral_withDensity_eq_integral_toReal_smul₀ hρae
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) f]
  change (∫ x in S, (ρ x).toReal * f x ∂volume) = _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal * f x = _
  rw [ENNReal.toReal_ofReal (le_of_lt (by
    simp [GKEK.gibbsDensity, Real.exp_pos]))]

/-- The source term splits under the compactly supported cutoff in the proof of equation
(ca:eq:kinetic-localized-energy). -/
theorem kineticLocalizedEnergy_splitSource {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ) (hε : 0 < ε)
    (χ : GKEK.Phase d → ℝ) (hχ : ContinuousOn χ (tsupport χ))
    (hχcompact : HasCompactSupport χ) (w : GKEK.Phase d → ℝ)
    (hw : ContinuousOn w (tsupport χ)) (r c : GKEK.Phase d → ℝ)
    (hr : IntegrableOn r (tsupport χ) volume)
    (hc : IntegrableOn c (tsupport χ) volume) :
    (∫ x, χ x * w x * (r x - c x) ∂GKEK.gibbs U ε) =
      (∫ x, χ x * w x * r x ∂GKEK.gibbs U ε) -
        (∫ x, χ x * w x * c x ∂GKEK.gibbs U ε) := by
  let S : Set (GKEK.Phase d) := tsupport χ
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hS : IsCompact S := by
    simpa [S, HasCompactSupport] using hχcompact
  have hSmeas : MeasurableSet S := hS.measurableSet
  have hχzero : ∀ x ∉ S, χ x = 0 := by
    intro x hx
    by_contra hne
    exact hx (subset_tsupport χ (show x ∈ Function.support χ from hne))
  have hρcont : Continuous ρ := by
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
      ((continuous_norm.comp hp).pow 2).div_const 2
    have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
      (hU.comp hq).add hkin
    change Continuous (fun x : GKEK.Phase d =>
      Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hcoeffcont : ContinuousOn (fun x => ρ x * (χ x * w x)) S :=
    hρcont.continuousOn.mul (hχ.mul hw)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hcoeffcont
  have hcoeffmeas : AEStronglyMeasurable (fun x => ρ x * (χ x * w x))
      (volume.restrict S) := hcoeffcont.aestronglyMeasurable hSmeas
  have hcoeffbound : ∀ᵐ x ∂volume.restrict S, ‖ρ x * (χ x * w x)‖ ≤ B := by
    filter_upwards [ae_restrict_mem hSmeas] with x hx
    exact hB x hx
  have hr' : Integrable r (volume.restrict S) := hr
  have hc' : Integrable c (volume.restrict S) := hc
  have hR : Integrable (fun x => ρ x * (χ x * w x * r x))
      (volume.restrict S) := by
    simpa [mul_assoc] using hr'.bdd_mul hcoeffmeas hcoeffbound
  have hC : Integrable (fun x => ρ x * (χ x * w x * c x))
      (volume.restrict S) := by
    simpa [mul_assoc] using hc'.bdd_mul hcoeffmeas hcoeffbound
  calc
    (∫ x, χ x * w x * (r x - c x) ∂GKEK.gibbs U ε) =
        ∫ x in S, χ x * w x * (r x - c x) ∂GKEK.gibbs U ε :=
      kineticLocalizedEnergy_integral_eq_setIntegral_of_eq_zero_off
        (GKEK.gibbs U ε) S hSmeas _ (by
          intro x hx
          simp [hχzero x hx])
    _ = ∫ x in S, ρ x * (χ x * w x * (r x - c x)) ∂volume :=
      kineticLocalizedEnergy_integral_gibbs_density_on_compact U hU ε hε S hS _
    _ = (∫ x in S, ρ x * (χ x * w x * r x) ∂volume) -
          (∫ x in S, ρ x * (χ x * w x * c x) ∂volume) := by
      calc
        _ = ∫ x in S,
            (ρ x * (χ x * w x * r x) - ρ x * (χ x * w x * c x)) ∂volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hSmeas] with x hx
          ring
        _ = _ := integral_sub hR hC
    _ = (∫ x, χ x * w x * r x ∂GKEK.gibbs U ε) -
          (∫ x, χ x * w x * c x ∂GKEK.gibbs U ε) := by
      rw [← kineticLocalizedEnergy_integral_gibbs_density_on_compact U hU ε hε S hS,
        ← kineticLocalizedEnergy_integral_gibbs_density_on_compact U hU ε hε S hS]
      rw [← kineticLocalizedEnergy_integral_eq_setIntegral_of_eq_zero_off
        (GKEK.gibbs U ε) S hSmeas _ (by
          intro x hx
          simp [hχzero x hx]),
        ← kineticLocalizedEnergy_integral_eq_setIntegral_of_eq_zero_off
        (GKEK.gibbs U ε) S hSmeas _ (by
          intro x hx
          simp [hχzero x hx])]

end GKEK.Internal.Capacity

end
