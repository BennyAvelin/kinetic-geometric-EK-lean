/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.PropWeightedControl
public import GeometricKineticEK.Helper.Wells.EqAbsorbedAverageEquation
public import GeometricKineticEK.Helper.Wells.PropAbsorbedDecayAverageEnergy
public import GeometricKineticEK.Helper.Wells.EqAbsorbedAverageLower

/-! # Uniform halving time for the absorbed evolution -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem absorbedDecayHalving_eLpNormSq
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

private theorem absorbedDecayHalvingPositiveDimension {d : ℕ}
    {U : GKEK.Pos d → ℝ} {q_a q_b : GKEK.Pos d}
    (hStanding : GKEK.Standing U q_a q_b) : 1 ≤ d := by
  by_contra h
  have hd : d = 0 := by omega
  subst d
  exact hStanding.ne (Subsingleton.elim _ _)

/-- The halving step in the proof of Proposition (prop:absorbed-decay). The weighted-control,
time-average energy, and average lower-bound estimates give a single penalty-one interval on which
every admissible evolution loses at least half its Gibbs (L^2) norm. -/
theorem absorbed_decay_halving {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam R η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (hR : max (U q_a) (U q_b) < R)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ)
    (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    ∃ Cη : ℝ, 0 < Cη ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ _hεle : ε ≤ 1,
      ∀ (v : ℝ → GKEK.Phase d → ℝ),
        GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
          hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
          (fun x => Set.indicator (interior A.1 ∪ interior B.1)
              (fun _ => (1 : ℝ)) x +
            Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x) v →
        ∀ t : ℝ, 0 ≤ t →
          let τ := 4 * Cη * ε⁻¹ * Real.exp (η / ε)
          1 ≤ τ ∧
            (eLpNorm (v (t + τ)) 2 (GKEK.gibbs U ε)).toReal ≤
              (1 / 2) * (eLpNorm (v t) 2 (GKEK.gibbs U ε)).toReal := by
  classical
  have hd : 1 ≤ d := absorbedDecayHalvingPositiveDimension hStanding
  have hqa_min : IsLocalMin U q_a := by
    have hqa_mem : q_a ∈ ({q_a, q_b} : Set (GKEK.Pos d)) := by simp
    rw [← hStanding.minima] at hqa_mem
    exact hqa_mem
  have hqb_min : IsLocalMin U q_b := by
    have hqb_mem : q_b ∈ ({q_a, q_b} : Set (GKEK.Pos d)) := by simp
    rw [← hStanding.minima] at hqb_mem
    exact hqb_mem
  have hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b := by
    intro q hq
    have hq_mem : q ∈ ({q_a, q_b} : Set (GKEK.Pos d)) := by
      rw [← hStanding.minima]
      exact hq
    simpa using hq_mem
  have hA_closed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hB_closed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  obtain ⟨C₀, hC₀, hControl⟩ := weighted_control hd U hU_lip hU_nonneg
    hU_confined q_a q_b hStanding γ lam R η hγ hη hlam hR A B hAB
    r_a r_b hra hrb hA_ball hB_ball hAwell hBwell
  let Cbase : ℝ := C₀ * (γ⁻¹ + 10) + 1
  let Cη : ℝ := max Cbase 1
  have hCbase : 0 < Cbase := by
    dsimp [Cbase]
    positivity
  have hCη : 0 < Cη := by
    dsimp [Cη]
    exact lt_of_lt_of_le hCbase (le_max_left _ _)
  have hCbase_le : Cbase ≤ Cη := by
    dsimp [Cη]
    exact le_max_left _ _
  refine ⟨Cη, hCη, ?_⟩
  intro ε hε _hεle v hv t ht
  dsimp only
  let τ : ℝ := 4 * Cη * ε⁻¹ * Real.exp (η / ε)
  have hτ : 1 ≤ τ := by
    dsimp [τ]
    have hεinv : 1 ≤ ε⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right _hεle (inv_nonneg.mpr hε.le)
      simpa [hε.ne'] using hmul
    have hexp : 1 ≤ Real.exp (η / ε) :=
      Real.one_le_exp (div_nonneg hη.le hε.le)
    have hCeta_one : 1 ≤ Cη := le_max_right _ _
    have hmul1 : 1 ≤ Cη * ε⁻¹ := one_le_mul_of_one_le_of_one_le hCeta_one hεinv
    have hmul2 : 1 ≤ Cη * ε⁻¹ * Real.exp (η / ε) :=
      one_le_mul_of_one_le_of_one_le hmul1 hexp
    nlinarith
  have hτpos : 0 < τ := lt_of_lt_of_le (by norm_num) hτ
  have hτnonneg : 0 ≤ τ := le_of_lt hτpos
  let K : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  let H : Set (GKEK.Phase d) := {x | R ≤ GKEK.ham U x}
  let κ : GKEK.Phase d → ℝ := fun x =>
    Set.indicator K (fun _ => (1 : ℝ)) x + Set.indicator H (fun _ => (1 : ℝ)) x
  have hκ : ∀ x, 0 ≤ κ x ∧ κ x ≤ 2 := by
    intro x
    by_cases hxK : x ∈ K
    · by_cases hxH : x ∈ H
      · norm_num [κ, hxK, hxH]
      · norm_num [κ, hxK, hxH]
    · by_cases hxH : x ∈ H
      · norm_num [κ, hxK, hxH]
      · norm_num [κ, hxK, hxH]
  have hvκ : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0) κ v := by
    simpa [κ, K, H] using hv
  let W : GKEK.Phase d → ℝ := fun x =>
    ∫ s in Set.Icc t (t + τ), v s x ∂volume
  let r : GKEK.Phase d → ℝ := fun x => v t x - v (t + τ) x - κ x * W x
  obtain ⟨hWmem, hrmem, G, hGmem, hGweak, hEquation,
    hGradientBound, hAbsorptionBound, hSourceBound⟩ :=
      absorbed_decay_average_energy hd U hU_lip hU_nonneg hU_confined
        γ ε hγ hε _hεle κ hκ v hvκ t τ ht hτpos
  obtain ⟨_, _, hAeq⟩ := A.2
  obtain ⟨_, _, hBeq⟩ := B.2
  let μ := GKEK.gibbs U ε
  have hGIntegral :
      ∫ x, ‖G x‖ ^ 2 ∂μ ≤
        τ / (2 * γ * ε) * (eLpNorm (v t) 2 μ).toReal ^ 2 := by
    rw [← absorbedDecayHalving_eLpNormSq μ G hGmem]
    exact hGradientBound
  have hSourceIntegral :
      ∫ x, r x ^ 2 ∂μ ≤
        (6 + 3 * τ) * (eLpNorm (v t) 2 μ).toReal ^ 2 := by
    have hrNormSq : (eLpNorm r 2 μ).toReal ^ 2 = ∫ x, r x ^ 2 ∂μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        absorbedDecayHalving_eLpNormSq μ r hrmem
    rw [← hrNormSq]
    exact hSourceBound
  have hWIntegralNorm :
      (eLpNorm W 2 μ).toReal ^ 2 = ∫ x, W x ^ 2 ∂μ := by
    simpa [Real.norm_eq_abs, sq_abs] using absorbedDecayHalving_eLpNormSq μ W hWmem
  have hWsq : Integrable (fun x => W x ^ 2) μ := hWmem.integrable_sq
  have hKmeas : MeasurableSet K :=
    (isOpen_interior.union isOpen_interior).measurableSet
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hhamcont : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU_lip.continuous.comp hqcont).add
      (((continuous_norm.comp hpcont).pow 2).div_const 2)
  have hHmeas : MeasurableSet H :=
    (isClosed_Ici.preimage hhamcont).measurableSet
  have hKindicator : Integrable (K.indicator (fun x => W x ^ 2)) μ :=
    hWsq.indicator hKmeas
  have hHindicator : Integrable (H.indicator (fun x => W x ^ 2)) μ :=
    hWsq.indicator hHmeas
  have hAbsorptionIntegral :
      (∫ x in K, W x ^ 2 ∂μ) + (∫ x in H, W x ^ 2 ∂μ) =
        ∫ x, κ x * W x ^ 2 ∂μ := by
    rw [← integral_indicator hKmeas, ← integral_indicator hHmeas]
    rw [← integral_add hKindicator hHindicator]
    congr 1
    funext x
    by_cases hxK : x ∈ K
    · by_cases hxH : x ∈ H
      · simp [κ, hxK, hxH]
        ring
      · simp [κ, hxK, hxH]
    · by_cases hxH : x ∈ H
      · simp [κ, hxK, hxH]
      · simp [κ, hxK, hxH]
  have hKnonneg : 0 ≤ ∫ x in K, W x ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg (W x)
  have hHnonneg : 0 ≤ ∫ x in H, W x ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg (W x)
  have hKbound :
      ∫ x in K, W x ^ 2 ∂μ ≤ τ / 2 * (eLpNorm (v t) 2 μ).toReal ^ 2 := by
    rw [← hAbsorptionIntegral] at hAbsorptionBound
    linarith
  have hHbound :
      ∫ x in H, W x ^ 2 ∂μ ≤ τ / 2 * (eLpNorm (v t) 2 μ).toReal ^ 2 := by
    rw [← hAbsorptionIntegral] at hAbsorptionBound
    linarith
  have hControlBound := hControl ε hε _hεle W r G hWmem hGmem hrmem hGweak hEquation
  have hTermsBound :
      (∫ x, ‖G x‖ ^ 2 ∂μ) + (∫ x, r x ^ 2 ∂μ) +
        (∫ x in K, W x ^ 2 ∂μ) ≤
          (τ / (2 * γ * ε) + (6 + 3 * τ) + τ / 2) *
            (eLpNorm (v t) 2 μ).toReal ^ 2 := by
    nlinarith [hGIntegral, hSourceIntegral, hKbound]
  have hεinv : 1 ≤ ε⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right _hεle (inv_nonneg.mpr hε.le)
    simpa [hε.ne'] using hmul
  have hεinv_nonneg : 0 ≤ ε⁻¹ := le_trans (by norm_num) hεinv
  have hexp : 1 ≤ Real.exp (η / ε) :=
    Real.one_le_exp (div_nonneg hη.le hε.le)
  have hfrac : τ / (2 * γ * ε) = τ * ε⁻¹ * (1 / (2 * γ)) := by
    field_simp [hγ.ne', hε.ne']
  have hsmall : 1 / (2 * γ) ≤ γ⁻¹ := by
    field_simp [hγ.ne']
    nlinarith [hγ]
  have hrateTail : 6 + 3 * τ + τ / 2 ≤ 10 * (τ * ε⁻¹) := by
    have hτle : τ ≤ τ * ε⁻¹ :=
      le_mul_of_one_le_right hτnonneg hεinv
    nlinarith [hτ, hτle]
  have hinner :
      τ / (2 * γ * ε) + (6 + 3 * τ) + τ / 2 ≤
        (γ⁻¹ + 10) * (τ * ε⁻¹) := by
    calc
      _ = τ / (2 * γ * ε) + (6 + 3 * τ + τ / 2) := by ring
      _ ≤ τ * ε⁻¹ * γ⁻¹ + 10 * (τ * ε⁻¹) := by
        apply add_le_add
        · rw [hfrac]
          exact mul_le_mul_of_nonneg_left hsmall
            (mul_nonneg hτnonneg hεinv_nonneg)
        · exact hrateTail
      _ = (γ⁻¹ + 10) * (τ * ε⁻¹) := by ring
  have hrateHalf : τ / 2 ≤ τ * ε⁻¹ * Real.exp (η / ε) := by
    calc
      τ / 2 ≤ τ := by linarith [hτ]
      _ ≤ τ * ε⁻¹ := le_mul_of_one_le_right hτnonneg hεinv
      _ ≤ τ * ε⁻¹ * Real.exp (η / ε) :=
        le_mul_of_one_le_right (mul_nonneg hτnonneg hεinv_nonneg) hexp
  have hcoeff :
      C₀ * Real.exp (η / ε) *
          (τ / (2 * γ * ε) + (6 + 3 * τ) + τ / 2) + τ / 2 ≤
        Cbase * (τ * ε⁻¹ * Real.exp (η / ε)) := by
    calc
      _ ≤ C₀ * Real.exp (η / ε) * ((γ⁻¹ + 10) * (τ * ε⁻¹)) + τ / 2 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hinner
            (mul_nonneg hC₀ (Real.exp_nonneg _))) le_rfl
      _ ≤ C₀ * Real.exp (η / ε) * ((γ⁻¹ + 10) * (τ * ε⁻¹)) +
          τ * ε⁻¹ * Real.exp (η / ε) := add_le_add le_rfl hrateHalf
      _ = Cbase * (τ * ε⁻¹ * Real.exp (η / ε)) := by
        dsimp [Cbase]
        ring
  have hWIntegralBound :
      ∫ x, W x ^ 2 ∂μ ≤
        Cbase * (τ * ε⁻¹ * Real.exp (η / ε)) *
          (eLpNorm (v t) 2 μ).toReal ^ 2 := by
    calc
      ∫ x, W x ^ 2 ∂μ ≤
          C₀ * Real.exp (η / ε) *
              ((∫ x, ‖G x‖ ^ 2 ∂μ) + (∫ x, r x ^ 2 ∂μ) +
                (∫ x in K, W x ^ 2 ∂μ)) +
            ∫ x in H, W x ^ 2 ∂μ := hControlBound
      _ ≤ (C₀ * Real.exp (η / ε) *
              ((τ / (2 * γ * ε) + (6 + 3 * τ) + τ / 2) *
                (eLpNorm (v t) 2 μ).toReal ^ 2)) +
            τ / 2 * (eLpNorm (v t) 2 μ).toReal ^ 2 := by
        have hfactor : 0 ≤ C₀ * Real.exp (η / ε) :=
          mul_nonneg hC₀ (Real.exp_nonneg _)
        exact add_le_add
          (mul_le_mul_of_nonneg_left hTermsBound hfactor) hHbound
      _ = (C₀ * Real.exp (η / ε) *
              (τ / (2 * γ * ε) + (6 + 3 * τ) + τ / 2) + τ / 2) *
            (eLpNorm (v t) 2 μ).toReal ^ 2 := by ring
      _ ≤ Cbase * (τ * ε⁻¹ * Real.exp (η / ε)) *
            (eLpNorm (v t) 2 μ).toReal ^ 2 := by
        exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hWnormBound :
      (eLpNorm W 2 μ).toReal ^ 2 ≤
        Cbase * (τ * ε⁻¹ * Real.exp (η / ε)) *
          (eLpNorm (v t) 2 μ).toReal ^ 2 := by
    rw [hWIntegralNorm]
    exact hWIntegralBound
  have hLower := absorbed_average_lower (by omega : 0 < d) U hU_lip
    hU_nonneg hU_confined q_a q_b hqa_min hqb_min hStanding.ne hminima
    γ ε hγ hε _hεle lam A.1 B.1 hA_closed hB_closed hAB R hR v hvκ t τ ht hτpos
  have hLowerReal :
      τ * (eLpNorm (v (t + τ)) 2 μ).toReal ≤ (eLpNorm W 2 μ).toReal := by
    have hLowerENN : ENNReal.ofReal τ * eLpNorm (v (t + τ)) 2 μ ≤
        eLpNorm W 2 μ := by
      simpa [W] using hLower
    have hLeftFinite : ENNReal.ofReal τ * eLpNorm (v (t + τ)) 2 μ < ⊤ :=
      lt_of_le_of_lt hLowerENN hWmem.eLpNorm_lt_top
    have hReal :=
      (ENNReal.toReal_le_toReal hLeftFinite.ne hWmem.eLpNorm_lt_top.ne).2 hLowerENN
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτnonneg] using hReal
  have hEndNonneg : 0 ≤ (eLpNorm (v (t + τ)) 2 μ).toReal := ENNReal.toReal_nonneg
  have hWNonneg : 0 ≤ (eLpNorm W 2 μ).toReal := ENNReal.toReal_nonneg
  have hInitialNonneg : 0 ≤ (eLpNorm (v t) 2 μ).toReal := ENNReal.toReal_nonneg
  have hLowerSq :
      (τ * (eLpNorm (v (t + τ)) 2 μ).toReal) ^ 2 ≤
        (eLpNorm W 2 μ).toReal ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hτnonneg hEndNonneg) hWNonneg).2 hLowerReal
  have hNormHalf :
      (eLpNorm (v (t + τ)) 2 μ).toReal ≤
        (1 / 2) * (eLpNorm (v t) 2 μ).toReal := by
    have hSquare :
        (τ * (eLpNorm (v (t + τ)) 2 μ).toReal) ^ 2 ≤
          (τ / 2 * (eLpNorm (v t) 2 μ).toReal) ^ 2 := by
      calc
        _ ≤ (eLpNorm W 2 μ).toReal ^ 2 := hLowerSq
        _ ≤ (τ ^ 2 / 4) * (eLpNorm (v t) 2 μ).toReal ^ 2 := by
          calc
            _ ≤ Cbase * (τ * ε⁻¹ * Real.exp (η / ε)) *
                (eLpNorm (v t) 2 μ).toReal ^ 2 := hWnormBound
            _ ≤ Cη * (τ * ε⁻¹ * Real.exp (η / ε)) *
                (eLpNorm (v t) 2 μ).toReal ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_right hCbase_le
                (mul_nonneg (mul_nonneg hτnonneg hεinv_nonneg) (Real.exp_nonneg _))
            _ = (τ ^ 2 / 4) * (eLpNorm (v t) 2 μ).toReal ^ 2 := by
              dsimp [τ]
              ring
        _ = (τ / 2 * (eLpNorm (v t) 2 μ).toReal) ^ 2 := by ring
    have hLinear :=
      (sq_le_sq₀ (mul_nonneg hτnonneg hEndNonneg)
        (mul_nonneg (by positivity) hInitialNonneg)).mp hSquare
    have hLinear' :
        τ * (eLpNorm (v (t + τ)) 2 μ).toReal ≤
          τ * ((1 / 2) * (eLpNorm (v t) 2 μ).toReal) := by
      calc
        _ ≤ τ / 2 * (eLpNorm (v t) 2 μ).toReal := hLinear
        _ = τ * ((1 / 2) * (eLpNorm (v t) 2 μ).toReal) := by ring
    exact le_of_mul_le_mul_left hLinear' hτpos
  exact ⟨hτ, hNormHalf⟩

end GKEK.Internal.Wells

end
