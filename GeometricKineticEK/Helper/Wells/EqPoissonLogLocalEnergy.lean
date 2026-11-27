/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPoissonReciprocalBound
public import GeometricKineticEK.Helper.Wells.EqPoissonCutoffProperties
public import GeometricKineticEK.Helper.Wells.EqPoissonGap

/-! # Local unweighted logarithmic energy estimates -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem poissonLogLocalEnergy_measureLeGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε S : ℝ) (hε : 0 < ε)
    (Q : Set (GKEK.Phase d)) (hQmeas : MeasurableSet Q)
    (hham : ∀ x ∈ Q, GKEK.ham U x ≤ S) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      volume.restrict Q ≤ c • (GKEK.gibbs U ε).restrict Q ∧
      c.toReal = Real.exp (S / ε) := by
  let K : ℝ := Real.exp (S / ε)
  let c : ℝ≥0∞ := ENNReal.ofReal K
  have hK : 0 < K := Real.exp_pos _
  have hc : c ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hctoreal : c.toReal = K := by
    exact ENNReal.toReal_ofReal (le_of_lt hK)
  let ρ : GKEK.Phase d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hpoint : (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict Q]
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hQmeas] with x hx
    have hreal : 1 ≤ K * GKEK.gibbsDensity U ε x := by
      change 1 ≤ Real.exp (S / ε) * Real.exp (-GKEK.ham U x / ε)
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hquot : 0 ≤ (S - GKEK.ham U x) / ε :=
        div_nonneg (sub_nonneg.mpr (hham x hx)) hε.le
      convert hquot using 1; ring
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (K * GKEK.gibbsDensity U ε x) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = c * ρ x := by
        rw [ENNReal.ofReal_mul (le_of_lt hK)]
  have hwith := withDensity_mono (μ := volume.restrict Q) hpoint
  have hwith' : volume.restrict Q ≤
      (volume.restrict Q).withDensity (fun x => c * ρ x) := by
    simpa using hwith
  have hscale := withDensity_smul' (μ := volume.restrict Q) c ρ
    (by simp [c])
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict Q).withDensity ρ =
      (GKEK.gibbs U ε).restrict Q := by
    dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hQmeas]
  rw [hrestrict] at hwith'
  exact ⟨c, hc, hwith', by simpa [K] using hctoreal⟩

private theorem poissonLogLocalEnergy_integralLe {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (Q : Set (GKEK.Phase d))
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hmeasure : volume.restrict Q ≤ c • (GKEK.gibbs (d := d) U ε).restrict Q)
    (f : GKEK.Phase d → ℝ)
    (hf : Integrable f ((GKEK.gibbs (d := d) U ε).restrict Q))
    (hnonneg : 0 ≤ᵐ[(GKEK.gibbs (d := d) U ε).restrict Q] f) :
    (∫ x, f x ∂(volume.restrict Q)) ≤
      c.toReal * ∫ x, f x ∂((GKEK.gibbs (d := d) U ε).restrict Q) := by
  have hfc : Integrable f (c • (GKEK.gibbs (d := d) U ε).restrict Q) :=
    hf.smul_measure hc
  have hnonnegc : 0 ≤ᵐ[c • (GKEK.gibbs (d := d) U ε).restrict Q] f :=
    Measure.ae_smul_measure hnonneg c
  have hle := integral_mono_measure hmeasure hnonnegc hfc
  rw [integral_smul_measure] at hle
  simpa [smul_eq_mul] using hle

/-- **Equation (eq:poisson-log-local-energy)**. The Gibbs-weighted reciprocal and logarithmic energy
estimates localize to the fixed product cube. -/
theorem poisson_log_local_energy {d : ℕ} (U : GKEK.Pos d → ℝ) (_hU_lip :
    LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ) (q₀ : GKEK.Pos d) (_hU_strict : ∃ r : ℝ, 0 < r
    ∧ ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q) (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (_hx₀D : GKEK.Phase.mk q₀ 0 ∈ D) (ϱ : ℝ) (_hϱ : 0 < ϱ) (_hballD : Metric.closedBall
    (GKEK.Phase.mk q₀ 0) ϱ ⊆ D) (_hbarrier : ∀ x ∈ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ,
    x ≠ GKEK.Phase.mk q₀ 0 → GKEK.ham U (GKEK.Phase.mk q₀ 0) < GKEK.ham U x) (b₁ b₂ b₃ r_q
    r_p : ℝ) (xQ : GKEK.Phase d) (_hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂
    ∧ b₂ < b₃ ∧ ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x) (_h_rq : 0 < r_q)
    (_h_rp : 0 < r_p) (Q : Set (GKEK.Phase d)) (hQ_D : closure Q ⊆ D) (_hQ : Q =
    GKEK.Internal.Wells.phaseProductCube xQ r_q r_p) (hQ_open : IsOpen Q) (hQsub : closure Q
    ⊆ {x | GKEK.ham U x < b₁}) (_hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q)) (χ :
    GKEK.Phase d → ℝ) (hχQ : ∀ x ∈ Q, χ x = 1) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀
    ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (T : GKEK.Phase d → ℝ), (∀ x ∈ D, 0 ≤ T x) → ∀ δ : ℝ, 0 < δ → ∀
    G : GKEK.Phase d → GKEK.Pos d, IntegrableOn (fun x => χ x ^ 2 / (T x + δ)) D (GKEK.gibbs
    U ε) → IntegrableOn (fun x => χ x ^ 2 * ‖G x‖ ^ 2) D (GKEK.gibbs U ε) → (∫ x in D, (χ x
    ^ 2 / (T x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2) ∂GKEK.gibbs U ε ≤ C₀ * ε * Real.exp
    (-b₁ / ε)) → IntegrableOn (fun x => ‖G x‖ ^ 2) Q volume ∧ IntegrableOn (fun x => 1 / (T
    x + δ)) Q volume ∧ (∫ x in Q, ‖G x‖ ^ 2 ∂volume ≤ C * Real.exp (-((b₁ - sSup (Set.image
    (GKEK.ham U) Q)) / ε)) ∧ ∫ x in Q, 1 / (T x + δ) ∂volume ≤ C * ε * Real.exp (-((b₁ -
    sSup (Set.image (GKEK.ham U) Q)) / ε))) := by
  let C : ℝ := max C₀ (2 * C₀ / γ)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hCγC : 2 * C₀ / γ ≤ C := le_max_right _ _
  refine ⟨C, hC, ?_⟩
  intro ε hε hεle T hT δ hδ G hrecip hgrad hbound
  let recip : GKEK.Phase d → ℝ := fun x => 1 / (T x + δ)
  let gradSq : GKEK.Phase d → ℝ := fun x => ‖G x‖ ^ 2
  let weightedRecip : GKEK.Phase d → ℝ := fun x => χ x ^ 2 / (T x + δ)
  let weightedGradSq : GKEK.Phase d → ℝ := fun x => χ x ^ 2 * ‖G x‖ ^ 2
  let coeff : ℝ := γ * ε / 2
  let μQ := (GKEK.gibbs U ε).restrict Q
  let μD := (GKEK.gibbs U ε).restrict D
  have hQD : Q ⊆ D := subset_trans subset_closure hQ_D
  have hSupper : BddAbove (GKEK.ham U '' Q) := by
    refine ⟨b₁, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact (hQsub (subset_closure hx)).le
  have hhamS : ∀ x ∈ Q, GKEK.ham U x ≤ sSup (GKEK.ham U '' Q) := by
    intro x hx
    exact le_csSup hSupper ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hmeasure, hctoreal⟩ := poissonLogLocalEnergy_measureLeGibbs U ε
    (sSup (GKEK.ham U '' Q)) (by assumption) Q hQ_open.measurableSet hhamS
  have hrecipD : Integrable weightedRecip μD := by
    simpa [weightedRecip, μD] using hrecip.integrable
  have hgradD : Integrable weightedGradSq μD := by
    simpa [weightedGradSq, μD] using hgrad.integrable
  have hrecipQweighted : Integrable weightedRecip μQ :=
    hrecipD.mono_measure (Measure.restrict_mono_set _ hQD)
  have hgradQweighted : Integrable weightedGradSq μQ :=
    hgradD.mono_measure (Measure.restrict_mono_set _ hQD)
  have hrecipQ : Integrable recip μQ := by
    apply hrecipQweighted.congr
    filter_upwards [ae_restrict_mem hQ_open.measurableSet] with x hx
    simp [weightedRecip, recip, hχQ x hx]
  have hgradQ : Integrable gradSq μQ := by
    apply hgradQweighted.congr
    filter_upwards [ae_restrict_mem hQ_open.measurableSet] with x hx
    simp [weightedGradSq, gradSq, hχQ x hx]
  have hrecipVol : Integrable recip (volume.restrict Q) :=
    hrecipQ.of_measure_le_smul hc hmeasure
  have hgradVol : Integrable gradSq (volume.restrict Q) :=
    hgradQ.of_measure_le_smul hc hmeasure
  have hrecipNonnegQ : 0 ≤ᵐ[μQ] recip := by
    filter_upwards [ae_restrict_mem hQ_open.measurableSet] with x hx
    have hden : 0 < T x + δ := by linarith [hT x (hQD hx)]
    exact le_of_lt (one_div_pos.mpr hden)
  have hgradNonnegQ : 0 ≤ᵐ[μQ] gradSq := by
    filter_upwards [] with x
    exact sq_nonneg ‖G x‖
  have hrecipNonnegD : 0 ≤ᵐ[μD] weightedRecip := by
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
    have hden : 0 < T x + δ := by linarith [hT x hx]
    dsimp [weightedRecip]
    positivity
  have hgradNonnegD : 0 ≤ᵐ[μD] weightedGradSq := by
    filter_upwards [] with x
    exact mul_nonneg (sq_nonneg (χ x)) (sq_nonneg ‖G x‖)
  have hcoeff : 0 < coeff := by
    dsimp [coeff]
    positivity
  have hcoeffGradD : Integrable (fun x => coeff * weightedGradSq x) μD := by
    simpa [weightedGradSq, coeff, smul_eq_mul, mul_comm] using hgradD.const_mul coeff
  let combined : GKEK.Phase d → ℝ :=
    fun x => weightedRecip x + coeff * weightedGradSq x
  have hcombinedD : Integrable combined μD := by
    exact hrecipD.add hcoeffGradD
  have hboundD : (∫ x, combined x ∂μD) ≤ C₀ * ε * Real.exp (-b₁ / ε) := by
    simpa [combined, weightedRecip, weightedGradSq, coeff, μD, mul_assoc] using hbound
  have hrecipLeBound : (∫ x, weightedRecip x ∂μD) ≤
      C₀ * ε * Real.exp (-b₁ / ε) := by
    apply (integral_mono_ae hrecipD hcombinedD ?_).trans hboundD
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
    have hden : 0 < T x + δ := by linarith [hT x hx]
    have hrec : 0 ≤ weightedRecip x := by
      dsimp [weightedRecip]
      positivity
    have hgrad : 0 ≤ weightedGradSq x :=
      mul_nonneg (sq_nonneg (χ x)) (sq_nonneg ‖G x‖)
    dsimp [combined]
    exact le_add_of_nonneg_right (mul_nonneg hcoeff.le hgrad)
  have hcoeffGradLeBound :
      (∫ x, coeff * weightedGradSq x ∂μD) ≤ C₀ * ε * Real.exp (-b₁ / ε) := by
    apply (integral_mono_ae hcoeffGradD hcombinedD ?_).trans hboundD
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
    have hden : 0 < T x + δ := by linarith [hT x hx]
    have hrec : 0 ≤ weightedRecip x := by
      dsimp [weightedRecip]
      positivity
    dsimp [combined]
    exact le_add_of_nonneg_left hrec
  have hgradIntegralD : (∫ x, weightedGradSq x ∂μD) ≤
      (2 * C₀ / γ) * Real.exp (-b₁ / ε) := by
    have hcoeffBound : coeff * (∫ x, weightedGradSq x ∂μD) ≤
        C₀ * ε * Real.exp (-b₁ / ε) := by
      simpa only [integral_const_mul] using hcoeffGradLeBound
    calc
      (∫ x, weightedGradSq x ∂μD) ≤
          (C₀ * ε * Real.exp (-b₁ / ε)) / coeff :=
        (le_div_iff₀ hcoeff).2 (by simpa [mul_comm] using hcoeffBound)
      _ = (2 * C₀ / γ) * Real.exp (-b₁ / ε) := by
        dsimp [coeff]
        field_simp [ne_of_gt hγ, ne_of_gt hε]
  have hrecipQleD :
      (∫ x, weightedRecip x ∂μQ) ≤ (∫ x, weightedRecip x ∂μD) :=
    integral_mono_measure (Measure.restrict_mono_set _ hQD) hrecipNonnegD hrecipD
  have hgradQleD :
      (∫ x, weightedGradSq x ∂μQ) ≤ (∫ x, weightedGradSq x ∂μD) :=
    integral_mono_measure (Measure.restrict_mono_set _ hQD) hgradNonnegD hgradD
  have hrecipEqQ : recip =ᵐ[μQ] weightedRecip := by
    filter_upwards [ae_restrict_mem hQ_open.measurableSet] with x hx
    simp [recip, weightedRecip, hχQ x hx]
  have hgradEqQ : gradSq =ᵐ[μQ] weightedGradSq := by
    filter_upwards [ae_restrict_mem hQ_open.measurableSet] with x hx
    simp [gradSq, weightedGradSq, hχQ x hx]
  have hrecipQIntegral : (∫ x, recip x ∂μQ) ≤
      C₀ * ε * Real.exp (-b₁ / ε) := by
    have hrecipQeq := integral_congr_ae hrecipEqQ
    calc
      (∫ x, recip x ∂μQ) ≤ (∫ x, weightedRecip x ∂μD) := by
        rw [hrecipQeq]
        exact hrecipQleD
      _ ≤ C₀ * ε * Real.exp (-b₁ / ε) := hrecipLeBound
  have hgradQIntegral : (∫ x, gradSq x ∂μQ) ≤
      (2 * C₀ / γ) * Real.exp (-b₁ / ε) := by
    have hgradQeq := integral_congr_ae hgradEqQ
    calc
      (∫ x, gradSq x ∂μQ) ≤ (∫ x, weightedGradSq x ∂μD) := by
        rw [hgradQeq]
        exact hgradQleD
      _ ≤ (2 * C₀ / γ) * Real.exp (-b₁ / ε) := hgradIntegralD
  have hrecipComparison := poissonLogLocalEnergy_integralLe U ε Q c hc hmeasure
    recip hrecipQ hrecipNonnegQ
  have hgradComparison := poissonLogLocalEnergy_integralLe U ε Q c hc hmeasure
    gradSq hgradQ hgradNonnegQ
  have hexp : Real.exp (sSup (GKEK.ham U '' Q) / ε) * Real.exp (-b₁ / ε) =
      Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hrecipFinal : (∫ x, recip x ∂(volume.restrict Q)) ≤
      C₀ * ε * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε)) := by
    calc
      _ ≤ c.toReal * ∫ x, recip x ∂μQ := hrecipComparison
      _ ≤ c.toReal * (C₀ * ε * Real.exp (-b₁ / ε)) :=
        mul_le_mul_of_nonneg_left hrecipQIntegral (ENNReal.toReal_nonneg)
      _ = C₀ * ε * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε)) := by
        rw [hctoreal]
        calc
          _ = C₀ * ε * (Real.exp (sSup (GKEK.ham U '' Q) / ε) *
              Real.exp (-b₁ / ε)) := by ring
          _ = _ := by rw [hexp]
  have hgradFinal : (∫ x, gradSq x ∂(volume.restrict Q)) ≤
      (2 * C₀ / γ) * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε)) := by
    calc
      _ ≤ c.toReal * ∫ x, gradSq x ∂μQ := hgradComparison
      _ ≤ c.toReal * ((2 * C₀ / γ) * Real.exp (-b₁ / ε)) :=
        mul_le_mul_of_nonneg_left hgradQIntegral (ENNReal.toReal_nonneg)
      _ = (2 * C₀ / γ) * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε)) := by
        rw [hctoreal]
        calc
          _ = (2 * C₀ / γ) * (Real.exp (sSup (GKEK.ham U '' Q) / ε) *
              Real.exp (-b₁ / ε)) := by ring
          _ = _ := by rw [hexp]
  dsimp [recip, gradSq] at hrecipFinal hgradFinal
  refine ⟨?_, ?_, ?_⟩
  · exact hgradVol
  · exact hrecipVol
  · constructor
    · calc
        _ ≤ (2 * C₀ / γ) * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε)) := hgradFinal
        _ ≤ C * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε)) :=
          mul_le_mul_of_nonneg_right hCγC (Real.exp_nonneg _)
    · calc
        _ ≤ C₀ * ε * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε)) := hrecipFinal
        _ = C₀ * (ε * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε))) := by ring
        _ ≤ C * (ε * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε))) :=
          mul_le_mul_of_nonneg_right hC₀C (by positivity)
        _ = C * ε * Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / ε)) := by ring
end GKEK.Internal.Wells

end
