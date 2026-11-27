/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Cauchy.CaEqStationaryPairing
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Equality of the finite-penalty kinetic masses -/

@[expose] public noncomputable section

namespace GKEK.Internal.Capacity

open MeasureTheory Set
open scoped ENNReal

private theorem kineticSoftMassEquality_withDensityRealApply
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Set α)
    (f : α → ℝ≥0∞) (hs : MeasurableSet s)
    (hf : AEMeasurable f (μ.restrict s))
    (hfinite : (μ.withDensity f) s < ⊤) :
    (μ.withDensity f s).toReal = ∫ x in s, (f x).toReal ∂μ := by
  have hlinfinite : (∫⁻ x in s, f x ∂μ) ≠ ⊤ := by
    rw [← withDensity_apply f hs]
    exact ne_of_lt hfinite
  have hrestrictedFinite : (∫⁻ x, f x ∂(μ.restrict s)) ≠ ⊤ := by
    simpa only [Measure.restrict_apply hs] using hlinfinite
  have htoRealIntegrable : Integrable (fun x => (f x).toReal) (μ.restrict s) :=
    integrable_toReal_of_lintegral_ne_top hf hrestrictedFinite
  have hftop : ∀ᵐ x ∂(μ.restrict s), f x < ⊤ := ae_lt_top' hf hrestrictedFinite
  have hrealLIntegral :
      ∫ x, (f x).toReal ∂(μ.restrict s) =
        (∫⁻ x, f x ∂(μ.restrict s)).toReal := by
    calc
      ∫ x, (f x).toReal ∂(μ.restrict s) =
          (∫⁻ x, ENNReal.ofReal ((f x).toReal) ∂(μ.restrict s)).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun x => ENNReal.toReal_nonneg)
          htoRealIntegrable.aestronglyMeasurable
      _ = (∫⁻ x, f x ∂(μ.restrict s)).toReal := by
        congr 1
        apply lintegral_congr_ae
        filter_upwards [hftop] with x hx
        exact ENNReal.ofReal_toReal (ne_of_lt hx)
  calc
    (μ.withDensity f s).toReal = (∫⁻ x in s, f x ∂μ).toReal := by
      rw [withDensity_apply f hs]
    _ = ∫ x in s, (f x).toReal ∂μ := by
      simpa only [Measure.restrict_apply hs] using hrealLIntegral.symm

private theorem kineticSoftMassEquality_phaseGaussianIntegrable {d : ℕ} {b : ℝ}
    (hb : 0 < b) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem kineticSoftMassEquality_gibbsDensityIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U)
    (hUconf : GKEK.Internal.Cauchy.QuadraticallyConfined U) :
    Integrable (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
  rcases hUconf with ⟨c, C, hc, _hC, hconf⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : GKEK.Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hconf x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : GKEK.Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    kineticSoftMassEquality_phaseGaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hhamContinuous : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hUlip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
      WithLp.continuous_snd 2 _ _
    unfold GKEK.ham
    exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hρcontinuous : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp (hhamContinuous.neg.div_const ε)
  have hρmeas : AEStronglyMeasurable (GKEK.gibbsDensity U ε) volume :=
    hρcontinuous.aestronglyMeasurable
  refine hmajor.mono' hρmeas (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) hε.le
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

private theorem kineticSoftMassEquality_gibbsMassFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U)
    (hUconf : GKEK.Internal.Cauchy.QuadraticallyConfined U) :
    GKEK.gibbsTotalMass U ε < ⊤ := by
  have hmassEq : GKEK.gibbsTotalMass U ε =
      ∫⁻ x : GKEK.Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
    simp [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity]
  rw [hmassEq]
  exact (kineticSoftMassEquality_gibbsDensityIntegrable U ε hε hUlip hUconf).lintegral_lt_top

private theorem kineticSoftMassEquality_densityMassToReal
    {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U)
    (hUconf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (ε k : ℝ) (hε : 0 < ε)
    (hk : 0 < k) (A : Set (GKEK.Phase d))
    (hA : IsBoundedLipschitzDomainClosure A)
    (h : C(GKEK.Phase d, ℝ)) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    (((GKEK.gibbs U ε).withDensity (fun x =>
      ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x))) A).toReal =
      ∫ x in A, k * (1 - h x) ∂GKEK.gibbs U ε) ∧
      (GKEK.gibbs U ε).withDensity (fun x =>
        ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x))) A < ⊤ := by
  rcases hA with ⟨Ω, hΩ, hAclosure⟩
  have hAcompact : IsCompact A := by
    rw [hAclosure]
    exact hΩ.1.isCompact_closure
  have hAmeas : MeasurableSet A := hAcompact.measurableSet
  let μ := GKEK.gibbs U ε
  let f : GKEK.Phase d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x))
  have hfmeas : Measurable f := by
    dsimp [f]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_const.indicator hAmeas)).mul
        (measurable_const.sub h.continuous.measurable))
  have hfdensity : f ≤ᵐ[μ] fun _ => ENNReal.ofReal k := by
    filter_upwards [] with x
    by_cases hx : x ∈ A
    · have hle : k * (1 - h x) ≤ k := by
        calc
          k * (1 - h x) ≤ k * 1 :=
            mul_le_mul_of_nonneg_left (sub_le_self 1 (hh x).1) hk.le
          _ = k := mul_one _
      simpa [f, Set.indicator_of_mem hx] using ENNReal.ofReal_le_ofReal hle
    · simp [f, Set.indicator, hx]
  have hmass := kineticSoftMassEquality_gibbsMassFinite U ε hε hUlip hUconf
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using hmass
  have hmeasureLe : μ.withDensity f ≤ μ.withDensity (fun _ => ENNReal.ofReal k) :=
    withDensity_mono hfdensity
  have hfinite : (μ.withDensity f) A < ⊤ := by
    have hbound : (μ.withDensity f) A ≤ ENNReal.ofReal k * μ Set.univ := by
      calc
        (μ.withDensity f) A ≤ (μ.withDensity (fun _ => ENNReal.ofReal k)) A :=
          hmeasureLe A
        _ ≤ (μ.withDensity (fun _ => ENNReal.ofReal k)) Set.univ :=
          measure_mono (subset_univ A)
        _ = ENNReal.ofReal k * μ Set.univ := by simp [withDensity_const]
    exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμfinite)
  have hreal := kineticSoftMassEquality_withDensityRealApply A f hAmeas
    hfmeas.aemeasurable.restrict hfinite
  refine ⟨?_, hfinite⟩
  calc
    (μ.withDensity (fun x =>
      ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x))) A).toReal =
        ∫ x in A, (f x).toReal ∂μ := by
      simpa [μ, f] using hreal
    _ = ∫ x in A, k * (1 - h x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hAmeas] with x hx
      have hnonneg : 0 ≤ k * (1 - h x) :=
        mul_nonneg hk.le (sub_nonneg.mpr (hh x).2)
      simp [f, Set.indicator_of_mem hx, ENNReal.toReal_ofReal hnonneg]

private theorem kineticSoftMassEquality_sourceBounded
    {d : ℕ} (A V : Set (GKEK.Phase d)) (hA : MeasurableSet A)
    (hV : MeasurableSet V) (k : ℝ) (hk : 0 < k)
    (h : GKEK.Phase d → ℝ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hhmeas : Measurable h) :
    (∀ x, ‖k * A.indicator (fun _ => (1 : ℝ)) x -
        k * V.indicator (fun _ => (1 : ℝ)) x * h x‖ ≤ 2 * k) ∧
      EssentiallyBoundedOn volume Set.univ
        (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
          k * V.indicator (fun _ => (1 : ℝ)) x * h x) := by
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.indicator (fun _ => (1 : ℝ)) x -
      k * V.indicator (fun _ => (1 : ℝ)) x * h x
  have hrmeas : Measurable r := by
    dsimp [r]
    exact (measurable_const.mul (measurable_const.indicator hA)).sub
      ((measurable_const.mul (measurable_const.indicator hV)).mul hhmeas)
  have hrbound (x : GKEK.Phase d) : ‖r x‖ ≤ 2 * k := by
    have hAind : 0 ≤ A.indicator (fun _ => (1 : ℝ)) x ∧
        A.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
    have hVind : 0 ≤ V.indicator (fun _ => (1 : ℝ)) x ∧
        V.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ V <;> simp [Set.indicator, hx]
    have hfirst :
        0 ≤ k * A.indicator (fun _ => (1 : ℝ)) x ∧
          k * A.indicator (fun _ => (1 : ℝ)) x ≤ k := by
      constructor
      · exact mul_nonneg hk.le hAind.1
      · nlinarith [mul_le_mul_of_nonneg_left hAind.2 hk.le]
    have hsecondFactor :
        0 ≤ k * V.indicator (fun _ => (1 : ℝ)) x ∧
          k * V.indicator (fun _ => (1 : ℝ)) x ≤ k := by
      constructor
      · exact mul_nonneg hk.le hVind.1
      · nlinarith [mul_le_mul_of_nonneg_left hVind.2 hk.le]
    have hsecond :
        0 ≤ k * V.indicator (fun _ => (1 : ℝ)) x * h x ∧
          k * V.indicator (fun _ => (1 : ℝ)) x * h x ≤ k := by
      constructor
      · exact mul_nonneg hsecondFactor.1 (hh x).1
      · calc
          k * V.indicator (fun _ => (1 : ℝ)) x * h x ≤ k * h x :=
            mul_le_mul_of_nonneg_right hsecondFactor.2 (hh x).1
          _ ≤ k := by nlinarith [mul_le_mul_of_nonneg_left (hh x).2 hk.le]
    have habs :
        |k * A.indicator (fun _ => (1 : ℝ)) x -
          k * V.indicator (fun _ => (1 : ℝ)) x * h x| ≤ k := by
      apply abs_le.mpr
      constructor <;> linarith [hfirst.1, hfirst.2, hsecond.1, hsecond.2]
    rw [Real.norm_eq_abs]
    dsimp [r]
    exact habs.trans (by linarith)
  have hrmem : MemLp r ⊤ volume :=
    memLp_top_of_bound hrmeas.aestronglyMeasurable (2 * k)
      (ae_of_all _ hrbound)
  exact ⟨by simpa [r] using hrbound, by simpa [r, EssentiallyBoundedOn] using hrmem⟩

set_option linter.style.haveILetI false in
/-- Equation (ca:eq:kinetic-soft-mass-equality); the equality, proved by stationary pairing and
cancellation of the common penalty term. -/
theorem kineticSoftMassEquality {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (h hStar : {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (G GStar : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ h.1 G)
    (hGStar : GKEK.HasWeakMomentumGradientOn Set.univ hStar.1 GStar)
    (hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hGStarMem : MemLp GStar (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hforward : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x))
    (hadjoint : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε hStar.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * hStar.1 x)) :
    ((kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB
      ⟨k, hk⟩ h hStar).1 A.1) =
      ((kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB
        ⟨k, hk⟩ h hStar).2.2.1 A.1) := by
  classical
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconf⟩
  have hAcompact : IsCompact A.1 := by
    rcases A.2 with ⟨Ω, hΩ, hAcl⟩
    rw [hAcl]
    exact hΩ.1.isCompact_closure
  have hAmeas : MeasurableSet A.1 := hAcompact.measurableSet
  let V : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  have hVmeas : MeasurableSet V := by
    dsimp [V]
    exact (isOpen_interior.union isOpen_interior).measurableSet
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x - k * V.indicator (fun _ => (1 : ℝ)) x * h.1 x
  let rStar : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * V.indicator (fun _ => (1 : ℝ)) x * hStar.1 x
  have hrEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1 r := by
    simpa [r, V] using hforward
  have hrStarEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε hStar.1 rStar := by
    simpa [rStar, V] using hadjoint
  have hhBounded : EssentiallyBoundedOn volume Set.univ h.1 := by
    have hmem : MemLp h.1 ⊤ volume :=
      memLp_top_of_bound h.1.continuous.aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h.2 x).1]
          exact (h.2 x).2)
    simpa [EssentiallyBoundedOn] using hmem
  have hStarBounded : EssentiallyBoundedOn volume Set.univ hStar.1 := by
    have hmem : MemLp hStar.1 ⊤ volume :=
      memLp_top_of_bound hStar.1.continuous.aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hStar.2 x).1]
          exact (hStar.2 x).2)
    simpa [EssentiallyBoundedOn] using hmem
  have hrBoundData := kineticSoftMassEquality_sourceBounded A.1 V hAmeas hVmeas
    k hk h.1 h.2 h.1.continuous.measurable
  have hrStarBoundData := kineticSoftMassEquality_sourceBounded A.1 V hAmeas hVmeas
    k hk hStar.1 hStar.2 hStar.1.continuous.measurable
  have hpair := GKEK.Internal.Cauchy.stationaryPairing hd U γ ε hγ hε
    hUlip hU0 hConf h.1 hStar.1 r rStar G GStar hrEq hrStarEq hG hGStar
    ⟨hhBounded, hStarBounded, hrBoundData.2, hrStarBoundData.2⟩ ⟨hGmem, hGStarMem⟩
  let μ := GKEK.gibbs U ε
  have hμfinite : μ Set.univ < ⊤ := by
    have hm := kineticSoftMassEquality_gibbsMassFinite U ε hε hUlip hConf
    simpa [μ, GKEK.gibbsTotalMass] using hm
  letI kineticSoftMassEqualityGibbsFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hhMeas : Measurable h.1 := h.1.continuous.measurable
  have hStarMeas : Measurable hStar.1 := hStar.1.continuous.measurable
  have hrMeas : Measurable r := by
    dsimp [r]
    exact (measurable_const.mul (measurable_const.indicator hAmeas)).sub
      ((measurable_const.mul (measurable_const.indicator hVmeas)).mul hhMeas)
  have hrStarMeas : Measurable rStar := by
    dsimp [rStar]
    exact (measurable_const.mul (measurable_const.indicator hAmeas)).sub
      ((measurable_const.mul (measurable_const.indicator hVmeas)).mul hStarMeas)
  have hhμ : MemLp h.1 ⊤ μ := memLp_top_of_bound hhMeas.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h.2 x).1]
      exact (h.2 x).2)
  have hStarμ : MemLp hStar.1 ⊤ μ := memLp_top_of_bound hStarMeas.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hStar.2 x).1]
      exact (hStar.2 x).2)
  have hrμ : MemLp r ⊤ μ := memLp_top_of_bound hrMeas.aestronglyMeasurable (2 * k)
    (ae_of_all _ fun x => by simpa [r, V] using hrBoundData.1 x)
  have hrStarμ : MemLp rStar ⊤ μ := memLp_top_of_bound hrStarMeas.aestronglyMeasurable (2 * k)
    (ae_of_all _ fun x => by simpa [rStar, V] using hrStarBoundData.1 x)
  have hrhStarInt : Integrable (fun x => r x * hStar.1 x) μ := by
    have hmem : MemLp (fun x => r x * hStar.1 x) ⊤ μ := MemLp.mul hrμ hStarμ
    exact hmem.integrable (by norm_num)
  have hhrStarInt : Integrable (fun x => h.1 x * rStar x) μ := by
    have hmem : MemLp (fun x => h.1 x * rStar x) ⊤ μ := MemLp.mul hhμ hrStarμ
    exact hmem.integrable (by norm_num)
  have hpairZero : ∫ x, r x * hStar.1 x - h.1 x * rStar x ∂μ = 0 := by
    rw [integral_sub hrhStarInt hhrStarInt, hpair]
    ring
  have hcancel (x : GKEK.Phase d) :
      r x * hStar.1 x - h.1 x * rStar x =
        k * A.1.indicator (fun _ => (1 : ℝ)) x * (hStar.1 x - h.1 x) := by
    simp only [r, rStar, V]
    ring
  have hsourceZero :
      ∫ x, k * A.1.indicator (fun _ => (1 : ℝ)) x *
        (hStar.1 x - h.1 x) ∂μ = 0 := by
    calc
      ∫ x, k * A.1.indicator (fun _ => (1 : ℝ)) x *
          (hStar.1 x - h.1 x) ∂μ =
        ∫ x, r x * hStar.1 x - h.1 x * rStar x ∂μ := by
          apply integral_congr_ae
          exact ae_of_all _ fun x => (hcancel x).symm
      _ = 0 := hpairZero
  have hsetZero :
      ∫ x in A.1, k * (hStar.1 x - h.1 x) ∂μ = 0 := by
    rw [← integral_indicator hAmeas]
    calc
      ∫ x, A.1.indicator (fun x => k * (hStar.1 x - h.1 x)) x ∂μ =
          ∫ x, k * A.1.indicator (fun _ => (1 : ℝ)) x *
            (hStar.1 x - h.1 x) ∂μ := by
          apply integral_congr_ae
          exact ae_of_all _ fun x => by
            by_cases hx : x ∈ A.1
            · simp [Set.indicator, hx]
            · simp [Set.indicator, hx]
      _ = 0 := hsourceZero
  have hrightInt : Integrable (fun x => k * (1 - hStar.1 x)) (μ.restrict A.1) := by
    have hmem : MemLp (fun x => k * (1 - hStar.1 x)) ⊤ (μ.restrict A.1) :=
      memLp_top_of_bound
        ((measurable_const.mul (measurable_const.sub hStarMeas)).aestronglyMeasurable.restrict)
        (2 * k) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.le
            (sub_nonneg.mpr (hStar.2 x).2))]
          nlinarith [hStar.2 x])
    exact hmem.integrable (by norm_num)
  have hdiffInt : Integrable (fun x => k * (hStar.1 x - h.1 x)) (μ.restrict A.1) := by
    have hmem : MemLp (fun x => k * (hStar.1 x - h.1 x)) ⊤ (μ.restrict A.1) :=
      memLp_top_of_bound
        ((measurable_const.mul (hStarMeas.sub hhMeas)).aestronglyMeasurable.restrict)
        (2 * k) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          apply abs_le.mpr
          constructor <;> nlinarith [hStar.2 x, h.2 x, hk.le])
    exact hmem.integrable (by norm_num)
  have hmassIntegrals :
      ∫ x in A.1, k * (1 - h.1 x) ∂μ =
        ∫ x in A.1, k * (1 - hStar.1 x) ∂μ := by
    calc
      ∫ x in A.1, k * (1 - h.1 x) ∂μ =
          ∫ x in A.1, k * (1 - hStar.1 x) ∂μ +
            ∫ x in A.1, k * (hStar.1 x - h.1 x) ∂μ := by
          rw [← integral_add hrightInt hdiffInt]
          apply integral_congr_ae
          exact ae_of_all _ fun x => by ring
      _ = ∫ x in A.1, k * (1 - hStar.1 x) ∂μ := by rw [hsetZero, add_zero]
  have _hAB := hAB
  let M := kineticSoftMeasures hd U hUlip hU0 ⟨c, hc, C, hC, hconf⟩
    γ hγ ε hε A B hAB ⟨k, hk⟩ h hStar
  have hmassA := kineticSoftMassEquality_densityMassToReal U hUlip
    hConf ε k hε hk A.1 A.2 h.1 h.2
  have hmassStarA := kineticSoftMassEquality_densityMassToReal U hUlip
    hConf ε k hε hk A.1 A.2 hStar.1 hStar.2
  have hreal : (M.1 A.1).toReal = (M.2.2.1 A.1).toReal := by
    simpa [M, kineticSoftMeasures] using
      hmassA.1.trans (hmassIntegrals.trans hmassStarA.1.symm)
  exact (ENNReal.toReal_eq_toReal_iff'
    (by simpa [M, kineticSoftMeasures] using ne_of_lt hmassA.2)
    (by simpa [M, kineticSoftMeasures] using ne_of_lt hmassStarA.2)).mp hreal

end GKEK.Internal.Capacity

end
