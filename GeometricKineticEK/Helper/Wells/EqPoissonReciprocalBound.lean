/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.gibbs
public import GeometricKineticEK.Helper.Wells.EqPoissonCutoffProperties
public import GeometricKineticEK.Helper.Wells.EqPoissonReciprocalIdentity

/-! # Exponential bound for the regularized reciprocal -/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open MeasureTheory Set
open scoped ENNReal

private theorem poissonReciprocalBound_gibbsDensityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (ε : ℝ) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hU_lip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    fun_prop
  change Continuous (fun x => Real.exp (-GKEK.ham U x / ε))
  have hham : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const (2 : ℝ))
  exact Real.continuous_exp.comp (hham.neg.div_const ε)

private theorem poissonReciprocalBound_gibbsIntegralEq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (ε : ℝ)
    (s : Set (GKEK.Phase d)) (hs : MeasurableSet s) (f : GKEK.Phase d → ℝ) :
    (∫ x in s, f x ∂GKEK.gibbs U ε) =
      ∫ x in s, GKEK.gibbsDensity U ε x * f x ∂volume := by
  have hρ := poissonReciprocalBound_gibbsDensityContinuous U hU_lip ε
  have hdenMeas : Measurable (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    ENNReal.measurable_ofReal.comp hρ.measurable
  change (∫ x in s, f x ∂volume.withDensity
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hdenMeas
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f hs]
  apply setIntegral_congr_fun hs
  intro x hx
  change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal * f x = _
  simp [GKEK.gibbsDensity, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private theorem poissonReciprocalBound_supportZero {d : ℕ}
    (P : GKEK.Phase d → GKEK.Pos d) (x : GKEK.Phase d)
    (hx : x ∉ tsupport P) : P x = 0 := by
  by_contra hne
  exact hx (subset_closure (Function.mem_support.mpr hne))

private theorem poissonReciprocalBound_supportEstimate {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (b₁ ε : ℝ) (hε : 0 < ε) (P : GKEK.Phase d → GKEK.Pos d)
    (χ : GKEK.Phase d → ℝ) (hP : GKEK.HasWeakMomentumGradientOn Set.univ χ P)
    (hP_compact : IsCompact (tsupport P))
    (hP_high : tsupport P ⊆ {x | b₁ ≤ GKEK.ham U x})
    (Lp : ℝ) (hLp : 0 ≤ Lp) (hP_bound : ∀ x, ‖P x‖ ≤ Lp)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D) :
    MemLp P 2 ((GKEK.gibbs U ε).restrict D) ∧
      (∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε) ≤
        Lp ^ 2 * (volume (tsupport P)).toReal * Real.exp (-b₁ / ε) := by
  classical
  let K := tsupport P
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let M : ℝ := Real.exp (-b₁ / ε)
  let c : ℝ≥0∞ := ENNReal.ofReal M
  have hKcompact : IsCompact K := by simpa [K] using hP_compact
  have hKmeas : MeasurableSet K := hKcompact.measurableSet
  have hMpos : 0 < M := by positivity
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hρ_bound : ∀ x ∈ K, ρ x ≤ M := by
    intro x hx
    have henergy : b₁ ≤ GKEK.ham U x := hP_high (by simpa [K] using hx)
    change Real.exp (-GKEK.ham U x / ε) ≤ Real.exp (-b₁ / ε)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg henergy) hε.le
  have hmeasure_le : (GKEK.gibbs U ε).restrict K ≤ c • volume.restrict K := by
    change (volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))).restrict K ≤ _
    rw [restrict_withDensity hKmeas]
    apply le_trans (withDensity_mono ?_) (by rw [withDensity_const])
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    apply ENNReal.ofReal_le_ofReal
    exact hρ_bound x (by simpa [K] using hx)
  have hPvol : MemLp P 2 (volume.restrict K) := by
    rcases hP with ⟨_, _, _, hLoc, _⟩
    exact hLoc K hKcompact (by simp [K])
  have hPweightedK : MemLp P 2 ((GKEK.gibbs U ε).restrict K) :=
    hPvol.of_measure_le_smul hc_top hmeasure_le
  have hPweightedDK : MemLp P 2 ((GKEK.gibbs U ε).restrict (D ∩ K)) := by
    apply hPweightedK.mono_measure
    exact Measure.restrict_mono_set (μ := GKEK.gibbs U ε) inter_subset_right
  have hPindicator : MemLp (K.indicator P) 2 ((GKEK.gibbs U ε).restrict D) := by
    rw [memLp_indicator_iff_restrict hKmeas.nullMeasurableSet]
    rw [Measure.restrict_restrict hKmeas, inter_comm]
    exact hPweightedDK
  have hPae : AEStronglyMeasurable P ((GKEK.gibbs U ε).restrict D) := by
    rcases hP with ⟨_, hmeas, _, _, _⟩
    have hmeasVol : AEStronglyMeasurable P volume := by
      simpa only [Measure.restrict_univ] using hmeas
    have hAC : (GKEK.gibbs U ε).restrict D ≪ volume := by
      apply Measure.AbsolutelyContinuous.trans
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      simpa [GKEK.gibbs] using
        (withDensity_absolutelyContinuous volume
          (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))))
    exact hmeasVol.mono_ac hAC
  have hPzero : ∀ x ∉ K, P x = 0 := by
    intro x hx
    exact poissonReciprocalBound_supportZero P x (by simpa [K] using hx)
  have hnorm_eq : (fun x => ‖K.indicator P x‖) =ᵐ[(GKEK.gibbs U ε).restrict D]
      (fun x => ‖P x‖) := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hPzero x hx]
  have hPweightedD : MemLp P 2 ((GKEK.gibbs U ε).restrict D) :=
    hPindicator.congr_norm hPae hnorm_eq
  have hPvolSq : Integrable (fun x => ‖P x‖ ^ 2) (volume.restrict K) := by
    exact (memLp_two_iff_integrable_sq_norm hPvol.aestronglyMeasurable).mp hPvol
  have hPvolSqGlobal : Integrable (fun x => ‖P x‖ ^ 2) volume := by
    have hIndicator : Integrable (K.indicator (fun x => ‖P x‖ ^ 2)) volume :=
      (integrable_indicator_iff hKmeas).2 hPvolSq
    apply hIndicator.congr
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hPzero x hx]
  have hρKmeas : AEStronglyMeasurable (K.indicator ρ) volume := by
    exact ((poissonReciprocalBound_gibbsDensityContinuous U hU_lip ε).measurable.indicator
      hKmeas).aestronglyMeasurable
  have hρKbound : ∀ᵐ x ∂volume, ‖K.indicator ρ x‖ ≤ M := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_pos (by change 0 < Real.exp _; exact Real.exp_pos _)]
      exact hρ_bound x hx
    · simp [hx, hMpos.le]
  have hweighted : Integrable (fun x => K.indicator ρ x * ‖P x‖ ^ 2) volume :=
    hPvolSqGlobal.bdd_mul hρKmeas hρKbound
  have hweighted_eq : (fun x => K.indicator ρ x * ‖P x‖ ^ 2) =ᵐ[volume]
      (fun x => ρ x * ‖P x‖ ^ 2) := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hPzero x hx]
  have hweighted' : Integrable (fun x => ρ x * ‖P x‖ ^ 2) volume :=
    hweighted.congr hweighted_eq
  let B : ℝ := M * Lp ^ 2
  have hBnonneg : 0 ≤ B := by positivity
  have hBbound : ∀ x, ρ x * ‖P x‖ ^ 2 ≤ K.indicator (fun _ => B) x := by
    intro x
    by_cases hx : x ∈ K
    · have hPnorm : ‖P x‖ ^ 2 ≤ Lp ^ 2 := by
        nlinarith [hP_bound x, norm_nonneg (P x)]
      have hρx := hρ_bound x hx
      have hρnonneg : 0 ≤ ρ x := le_of_lt (Real.exp_pos _)
      have hsqnonneg : 0 ≤ ‖P x‖ ^ 2 := sq_nonneg _
      have hmul := mul_le_mul hρx hPnorm hsqnonneg hMpos.le
      simpa [B, hx] using hmul
    · simp [hx, hPzero x hx]
  have hindicatorB : Integrable (K.indicator (fun _ => B)) volume := by
    rw [integrable_indicator_iff hKmeas]
    exact integrableOn_const (ne_of_lt hKcompact.measure_lt_top)
  have hDweighted : Integrable (D.indicator (fun x => ρ x * ‖P x‖ ^ 2)) volume :=
    hweighted'.indicator hD_open.measurableSet
  have hmono := integral_mono_ae hDweighted hindicatorB (ae_of_all _ fun x => by
    by_cases hxD : x ∈ D
    · simpa [hxD] using hBbound x
    · by_cases hxK : x ∈ K <;> simp [hxD, hxK, hBnonneg])
  have hboundIntegral : (∫ x, K.indicator (fun _ => B) x ∂volume) = B * (volume K).toReal := by
    rw [integral_indicator₀ hKmeas.nullMeasurableSet, integral_const, measureReal_def]
    simp [smul_eq_mul, mul_comm]
  have henergyBound : (∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε) ≤
      Lp ^ 2 * (volume K).toReal * M := by
    rw [poissonReciprocalBound_gibbsIntegralEq U hU_lip ε D hD_open.measurableSet
      (fun x => ‖P x‖ ^ 2)]
    rw [← integral_indicator₀ hD_open.measurableSet.nullMeasurableSet]
    calc
      _ ≤ ∫ x, K.indicator (fun _ => B) x ∂volume := hmono
      _ = B * (volume K).toReal := hboundIntegral
      _ = Lp ^ 2 * (volume K).toReal * M := by simp [B]; ring
  refine ⟨hPweightedD, ?_⟩
  simpa [K, M] using henergyBound

/-- The high-energy support estimate for the regularized reciprocal and its weighted gradient
(equation (eq:poisson-reciprocal-bound)). -/
theorem poisson_reciprocal_bound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ b₁ : ℝ) (hγ : 0 < γ)
    (χ : GKEK.Phase d → ℝ) (_hχ_compact : HasCompactSupport χ)
    (_hχ_lipschitz : ∃ Lχ : ℝ, 0 ≤ Lχ ∧
      ∀ x y, |χ x - χ y| ≤ Lχ * dist x y)
    (P : GKEK.Phase d → GKEK.Pos d)
    (hP : GKEK.HasWeakMomentumGradientOn Set.univ χ P)
    (hP_compact : IsCompact (tsupport P))
    (hP_high : tsupport P ⊆ {x | b₁ ≤ GKEK.ham U x})
    (hP_bound : ∃ Lp : ℝ, 0 ≤ Lp ∧ ∀ x, ‖P x‖ ≤ Lp)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (_hχ_D : tsupport χ ⊆ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ T : GKEK.Phase d → ℝ, (∀ x ∈ D, 0 ≤ T x) →
      ∀ δ : ℝ, 0 < δ → ∀ G : GKEK.Phase d → GKEK.Pos d,
      ∀ S : GKEK.Phase d → ℝ,
      IntegrableOn (fun x => χ x ^ 2 / (T x + δ)) D (GKEK.gibbs U ε) →
      MemLp (fun x => χ x • G x) 2 ((GKEK.gibbs U ε).restrict D) →
      (∀ x ∈ D, S x = 1 / (T x + δ) + γ * ε * ‖G x‖ ^ 2) →
      (∫ x in D, χ x ^ 2 * S x ∂GKEK.gibbs U ε =
        2 * γ * ε * ∫ x in D, χ x * inner ℝ (P x) (G x) ∂GKEK.gibbs U ε) →
      (∫ x in D,
        (χ x ^ 2 / (T x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2)
          ∂GKEK.gibbs U ε ≤ 2 * γ * ε * ∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε) ∧
      (2 * γ * ε * ∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε ≤
        C * ε * Real.exp (-b₁ / ε)) ∧
      (∫ x in D,
        (χ x ^ 2 / (T x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2)
          ∂GKEK.gibbs U ε ≤ C * ε * Real.exp (-b₁ / ε)) := by
  obtain ⟨Lp, hLp, hPbound⟩ := hP_bound
  let C : ℝ := 2 * γ * Lp ^ 2 * (volume (tsupport P)).toReal
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε hεle T hT δ hδ G S hrecip hG hS hidentity
  let μD := (GKEK.gibbs U ε).restrict D
  have hPestimate := poissonReciprocalBound_supportEstimate U hU_lip b₁ ε hε P χ hP
    hP_compact hP_high Lp hLp hPbound D hD_open
  have hPmem : MemLp P 2 μD := by simpa [μD] using hPestimate.1
  have hPenergy : Integrable (fun x => ‖P x‖ ^ 2) μD :=
    (memLp_two_iff_integrable_sq_norm hPmem.aestronglyMeasurable).mp hPmem
  have hGenergy : Integrable (fun x => χ x ^ 2 * ‖G x‖ ^ 2) μD := by
    have h := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
    convert h using 1
    funext x
    simp [norm_smul, mul_pow, sq_abs]
  have hPnorm : MemLp (fun x => ‖P x‖) 2 μD := hPmem.norm
  have hGnorm : MemLp (fun x => ‖χ x • G x‖) 2 μD := hG.norm
  have hnormProduct : Integrable (fun x => ‖P x‖ * ‖χ x • G x‖) μD :=
    hPnorm.integrable_mul hGnorm
  have hinnerMeas : AEStronglyMeasurable
      (fun x => inner ℝ (P x) (χ x • G x)) μD :=
    hPmem.aestronglyMeasurable.inner hG.aestronglyMeasurable
  have hinnerInt : Integrable (fun x => inner ℝ (P x) (χ x • G x)) μD :=
    hnormProduct.mono' hinnerMeas (Filter.Eventually.of_forall fun x =>
      norm_inner_le_norm (P x) (χ x • G x))
  have hcross :
      (∫ x in D, χ x * inner ℝ (P x) (G x) ∂GKEK.gibbs U ε) =
        ∫ x in D, inner ℝ (P x) (χ x • G x) ∂GKEK.gibbs U ε := by
    apply setIntegral_congr_fun hD_open.measurableSet
    intro x hx
    simp only [real_inner_smul_right]
  have hYoungPoint (x : GKEK.Phase d) :
      2 * inner ℝ (P x) (χ x • G x) ≤
        2 * ‖P x‖ ^ 2 + (1 / 2) * (χ x ^ 2 * ‖G x‖ ^ 2) := by
    have hab := real_inner_le_norm (P x) (χ x • G x)
    have hquad := sq_nonneg (2 * ‖P x‖ - ‖χ x • G x‖)
    have hnormSq : ‖χ x • G x‖ ^ 2 = χ x ^ 2 * ‖G x‖ ^ 2 := by
      simp [norm_smul, mul_pow, sq_abs]
    calc
      2 * inner ℝ (P x) (χ x • G x) ≤ 2 * (‖P x‖ * ‖χ x • G x‖) := by nlinarith
      _ ≤ 2 * ‖P x‖ ^ 2 + (1 / 2) * ‖χ x • G x‖ ^ 2 := by nlinarith
      _ = 2 * ‖P x‖ ^ 2 + (1 / 2) * (χ x ^ 2 * ‖G x‖ ^ 2) := by rw [hnormSq]
  have hYoungRhs : Integrable
      (fun x => 2 * ‖P x‖ ^ 2 + (1 / 2) * (χ x ^ 2 * ‖G x‖ ^ 2)) μD := by
    convert (hPenergy.const_mul 2).add (hGenergy.const_mul (1 / 2)) using 1
  have hinnerTwice : IntegrableOn
      (fun x => 2 * inner ℝ (P x) (χ x • G x)) D (GKEK.gibbs U ε) := by
    change Integrable (fun x => 2 * inner ℝ (P x) (χ x • G x)) μD
    convert hinnerInt.const_mul 2 using 1
  have hYoungRhsOn : IntegrableOn
      (fun x => 2 * ‖P x‖ ^ 2 + (1 / 2) * (χ x ^ 2 * ‖G x‖ ^ 2))
      D (GKEK.gibbs U ε) := by
    simpa [IntegrableOn, μD] using hYoungRhs
  have hYoungSet :
      (∫ x in D, 2 * inner ℝ (P x) (χ x • G x) ∂GKEK.gibbs U ε) ≤
        ∫ x in D,
          (2 * ‖P x‖ ^ 2 + (1 / 2) * (χ x ^ 2 * ‖G x‖ ^ 2))
            ∂GKEK.gibbs U ε := by
    exact setIntegral_mono_ae_restrict hinnerTwice hYoungRhsOn <| by
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
      exact hYoungPoint x
  have hYoungIntegral :
      2 * (∫ x in D, inner ℝ (P x) (χ x • G x) ∂GKEK.gibbs U ε) ≤
        2 * (∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε) +
          (1 / 2) * (∫ x in D, χ x ^ 2 * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε) := by
    calc
      _ = ∫ x in D, 2 * inner ℝ (P x) (χ x • G x) ∂GKEK.gibbs U ε := by
        rw [integral_const_mul]
      _ ≤ ∫ x in D,
          (2 * ‖P x‖ ^ 2 + (1 / 2) * (χ x ^ 2 * ‖G x‖ ^ 2))
            ∂GKEK.gibbs U ε := hYoungSet
      _ = (2 * (∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε)) +
          (1 / 2) * (∫ x in D, χ x ^ 2 * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε) := by
        have hPtwice : IntegrableOn (fun x => 2 * ‖P x‖ ^ 2) D (GKEK.gibbs U ε) := by
          change Integrable (fun x => 2 * ‖P x‖ ^ 2) μD
          convert hPenergy.const_mul 2 using 1
        have hGhalf : IntegrableOn
            (fun x => (1 / 2) * (χ x ^ 2 * ‖G x‖ ^ 2)) D (GKEK.gibbs U ε) := by
          change Integrable (fun x => (1 / 2) * (χ x ^ 2 * ‖G x‖ ^ 2)) μD
          convert hGenergy.const_mul (1 / 2) using 1
        rw [integral_add hPtwice hGhalf, integral_const_mul, integral_const_mul]
  have hYoungScaled :
      2 * γ * ε * (∫ x in D, inner ℝ (P x) (χ x • G x) ∂GKEK.gibbs U ε) ≤
        2 * γ * ε * (∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε) +
          (γ * ε / 2) * (∫ x in D, χ x ^ 2 * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε) := by
    calc
      _ = (γ * ε) * (2 * (∫ x in D,
          inner ℝ (P x) (χ x • G x) ∂GKEK.gibbs U ε)) := by ring
      _ ≤ (γ * ε) * (2 * (∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε) +
          (1 / 2) * (∫ x in D, χ x ^ 2 * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε)) :=
        mul_le_mul_of_nonneg_left hYoungIntegral (mul_nonneg hγ.le hε.le)
      _ = _ := by ring
  have hsplitPoint :
      (fun x => χ x ^ 2 * S x) =ᵐ[μD]
        (fun x => χ x ^ 2 / (T x + δ) +
          γ * ε * (χ x ^ 2 * ‖G x‖ ^ 2)) := by
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
    rw [hS x hx]
    ring
  have hGEscaled : Integrable
      (fun x => γ * ε * (χ x ^ 2 * ‖G x‖ ^ 2)) μD := by
    simpa [mul_comm] using hGenergy.const_mul (γ * ε)
  have hsplit :
      (∫ x in D, χ x ^ 2 * S x ∂GKEK.gibbs U ε) =
        (∫ x in D, χ x ^ 2 / (T x + δ) ∂GKEK.gibbs U ε) +
          γ * ε * (∫ x in D, χ x ^ 2 * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε) := by
    calc
      _ = ∫ x in D,
          (χ x ^ 2 / (T x + δ) + γ * ε * (χ x ^ 2 * ‖G x‖ ^ 2))
            ∂GKEK.gibbs U ε := integral_congr_ae hsplitPoint
      _ = _ := by
        rw [integral_add hrecip hGEscaled, integral_const_mul]
  have hrecipEnergy :
      (∫ x in D, χ x ^ 2 / (T x + δ) ∂GKEK.gibbs U ε) +
        γ * ε * (∫ x in D, χ x ^ 2 * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε) =
          2 * γ * ε * (∫ x in D, inner ℝ (P x) (χ x • G x) ∂GKEK.gibbs U ε) := by
    rw [← hsplit, hidentity, hcross]
  have hdesiredIntegral :
      (∫ x in D,
        (χ x ^ 2 / (T x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2)
          ∂GKEK.gibbs U ε) =
        (∫ x in D, χ x ^ 2 / (T x + δ) ∂GKEK.gibbs U ε) +
          (γ * ε / 2) * (∫ x in D, χ x ^ 2 * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε) := by
    have hTargetIntegrand :
        (fun x => χ x ^ 2 / (T x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2) =
          (fun x => χ x ^ 2 / (T x + δ) +
            (γ * ε / 2) * (χ x ^ 2 * ‖G x‖ ^ 2)) := by
      funext x
      ring
    have hscaledEnergy : Integrable
        (fun x => (γ * ε / 2) * (χ x ^ 2 * ‖G x‖ ^ 2)) μD := by
      simpa [mul_comm] using hGenergy.const_mul (γ * ε / 2)
    calc
      _ = ∫ x in D,
          (χ x ^ 2 / (T x + δ) +
            (γ * ε / 2) * (χ x ^ 2 * ‖G x‖ ^ 2)) ∂GKEK.gibbs U ε := by
        exact setIntegral_congr_fun hD_open.measurableSet
          (fun x hx => congrFun hTargetIntegrand x)
      _ = (∫ x in D, χ x ^ 2 / (T x + δ) ∂GKEK.gibbs U ε) +
          ∫ x in D, (γ * ε / 2) * (χ x ^ 2 * ‖G x‖ ^ 2)
            ∂GKEK.gibbs U ε := integral_add hrecip hscaledEnergy
      _ = _ := by rw [integral_const_mul]
  have hfirst :
      (∫ x in D,
        (χ x ^ 2 / (T x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2)
          ∂GKEK.gibbs U ε) ≤
        2 * γ * ε * (∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε) := by
    rw [hdesiredIntegral]
    linarith [hrecipEnergy, hYoungScaled]
  have hPboundGibbs := hPestimate.2
  have hsecond :
      2 * γ * ε * (∫ x in D, ‖P x‖ ^ 2 ∂GKEK.gibbs U ε) ≤
        C * ε * Real.exp (-b₁ / ε) := by
    have hcoeff : 0 ≤ 2 * γ * ε := by positivity
    have hmul := mul_le_mul_of_nonneg_left hPboundGibbs hcoeff
    dsimp [C]
    calc
      _ ≤ (2 * γ * ε) *
          (Lp ^ 2 * (volume (tsupport P)).toReal * Real.exp (-b₁ / ε)) := hmul
      _ = (2 * γ * Lp ^ 2 * (volume (tsupport P)).toReal) * ε *
          Real.exp (-b₁ / ε) := by ring
  exact ⟨hfirst, hsecond, hfirst.trans hsecond⟩

end GKEK.Internal.Wells

end
