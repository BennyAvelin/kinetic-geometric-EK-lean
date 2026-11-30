/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Oscillatory tail estimate
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace GKEK.Internal.Examples.Defect

private def oscillatoryTailArg (s : ℝ) : ℝ := 2 * (s ^ 2)⁻¹

private def oscillatoryTailPhase (s : ℝ) : ℝ := Real.sin (oscillatoryTailArg s)

private def oscillatoryTailPhaseDeriv (s : ℝ) : ℝ :=
  (-4 * s) * ((s ^ 2)⁻¹) ^ 2 * Real.cos (oscillatoryTailArg s)

private def oscillatoryTailIntegrand (s : ℝ) : ℝ :=
  s * Real.cos (oscillatoryTailArg s)

private theorem oscillatoryTail_volumeReal_Ioc {a b : ℝ} (hab : a ≤ b) :
    (volume (Ioc a b)).toReal = b - a := by
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem oscillatoryTail_integrand_continuousOn (L : ℝ) :
    ContinuousOn oscillatoryTailIntegrand (Ioc 0 L) := by
  have hsq : ContinuousOn (fun s : ℝ => s ^ 2) (Ioc 0 L) := continuousOn_id.pow 2
  have hsq_ne : ∀ s ∈ Ioc 0 L, s ^ 2 ≠ 0 := by
    intro s hs
    exact pow_ne_zero 2 (ne_of_gt hs.1)
  have hinv : ContinuousOn (fun s : ℝ => (s ^ 2)⁻¹) (Ioc 0 L) := hsq.inv₀ hsq_ne
  have harg : ContinuousOn oscillatoryTailArg (Ioc 0 L) := by
    exact continuousOn_const.mul hinv
  have hcos : ContinuousOn (fun s : ℝ => Real.cos (oscillatoryTailArg s)) (Ioc 0 L) := by
    change ContinuousOn (Real.cos ∘ oscillatoryTailArg) (Ioc 0 L)
    exact (Real.continuous_cos.continuousOn (s := Set.univ)).comp harg
      (fun s hs => Set.mem_univ _)
  change ContinuousOn (fun s : ℝ => s * Real.cos (oscillatoryTailArg s)) (Ioc 0 L)
  exact continuousOn_id.mul hcos

private theorem oscillatoryTail_phaseDeriv_continuousOn {a L : ℝ} (ha : 0 < a) :
    ContinuousOn oscillatoryTailPhaseDeriv (Icc a L) := by
  have hsq : ContinuousOn (fun s : ℝ => s ^ 2) (Icc a L) := continuousOn_id.pow 2
  have hsq_ne : ∀ s ∈ Icc a L, s ^ 2 ≠ 0 := by
    intro s hs
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hs.1))
  have hinv : ContinuousOn (fun s : ℝ => (s ^ 2)⁻¹) (Icc a L) := hsq.inv₀ hsq_ne
  have harg : ContinuousOn oscillatoryTailArg (Icc a L) := by
    exact continuousOn_const.mul hinv
  have hcos : ContinuousOn (fun s : ℝ => Real.cos (oscillatoryTailArg s)) (Icc a L) := by
    change ContinuousOn (Real.cos ∘ oscillatoryTailArg) (Icc a L)
    exact (Real.continuous_cos.continuousOn (s := Set.univ)).comp harg
      (fun s hs => Set.mem_univ _)
  have hcoef : ContinuousOn (fun s : ℝ => (-4 * s) * ((s ^ 2)⁻¹) ^ 2) (Icc a L) := by
    exact (continuousOn_const.mul continuousOn_id).mul (hinv.pow 2)
  change ContinuousOn
    (fun s : ℝ => ((-4 * s) * ((s ^ 2)⁻¹) ^ 2) * Real.cos (oscillatoryTailArg s)) (Icc a L)
  exact hcoef.mul hcos

private theorem oscillatoryTail_integrand_integrableOn (L : ℝ) :
    IntegrableOn oscillatoryTailIntegrand (Ioc 0 L) volume := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((oscillatoryTail_integrand_continuousOn L).aestronglyMeasurable measurableSet_Ioc) L ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs0 : 0 < s := hs.1
  calc
    ‖oscillatoryTailIntegrand s‖ = |s| * |Real.cos (oscillatoryTailArg s)| := by
      simp [oscillatoryTailIntegrand, Real.norm_eq_abs]
    _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = s := by rw [abs_of_pos hs0]; ring
    _ ≤ L := hs.2

private theorem oscillatoryTail_integrand_norm_le {s b : ℝ}
    (hs : s ∈ Ioc 0 b) : ‖oscillatoryTailIntegrand s‖ ≤ b := by
  have hs0 : 0 < s := hs.1
  calc
    ‖oscillatoryTailIntegrand s‖ = |s| * |Real.cos (oscillatoryTailArg s)| := by
      simp [oscillatoryTailIntegrand, Real.norm_eq_abs]
    _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = s := by rw [abs_of_pos hs0]; ring
    _ ≤ b := hs.2

private theorem oscillatoryTail_hasDerivAt_phase (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt oscillatoryTailPhase (oscillatoryTailPhaseDeriv s) s := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * s) / (s ^ 2) ^ 2) s :=
    hsq.inv (pow_ne_zero 2 hs)
  have harg : HasDerivAt oscillatoryTailArg ((2 * (-(2 * s) / (s ^ 2) ^ 2))) s := by
    exact hinv.const_mul 2
  have hphase : HasDerivAt oscillatoryTailPhase
      (Real.cos (oscillatoryTailArg s) * (2 * (-(2 * s) / (s ^ 2) ^ 2))) s := by
    exact (Real.hasDerivAt_sin _).comp s harg
  convert hphase using 1
  unfold oscillatoryTailPhaseDeriv oscillatoryTailArg
  field_simp [hs]
  ring_nf

private theorem oscillatoryTail_hasDerivAt_amplitude (s : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 4 / 4) (s ^ 3) s := by
  convert (hasDerivAt_pow 4 s).div_const 4 using 1
  ring

private theorem oscillatoryTail_cutoff_formula {a L : ℝ} (ha : 0 < a) (hLa : a ≤ L) :
    (∫ s in a..L, oscillatoryTailIntegrand s) =
      (a ^ 4 / 4) * oscillatoryTailPhase a - (L ^ 4 / 4) * oscillatoryTailPhase L +
        ∫ s in a..L, s ^ 3 * oscillatoryTailPhase s := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := L)
    (u := fun s : ℝ => s ^ 4 / 4)
    (v := oscillatoryTailPhase)
    (u' := fun s : ℝ => s ^ 3)
    (v' := oscillatoryTailPhaseDeriv)
    (fun s _hs => oscillatoryTail_hasDerivAt_amplitude s)
    (fun s hs => by
      have hs' : s ∈ Icc a L := by
        rw [Set.uIcc_of_le hLa] at hs
        exact hs
      have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hs'.1)
      exact oscillatoryTail_hasDerivAt_phase s hs0)
    (ContinuousOn.intervalIntegrable (μ := volume) (a := a) (b := L)
      (continuousOn_id.pow 3))
    (by
      have hcont : ContinuousOn oscillatoryTailPhaseDeriv (Icc a L) :=
        oscillatoryTail_phaseDeriv_continuousOn (a := a) (L := L) ha
      have hcont' : ContinuousOn oscillatoryTailPhaseDeriv (uIcc a L) := by
        rw [Set.uIcc_of_le hLa]
        exact hcont
      exact ContinuousOn.intervalIntegrable (μ := volume) (a := a) (b := L) hcont')
  have hprod : ∀ s ∈ Icc a L,
      (s ^ 4 / 4) * oscillatoryTailPhaseDeriv s = -oscillatoryTailIntegrand s := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hs.1)
    unfold oscillatoryTailPhaseDeriv oscillatoryTailIntegrand oscillatoryTailArg
    field_simp [hs0]
  have hneg : (∫ s in a..L, oscillatoryTailIntegrand s) =
      -∫ s in a..L, (s ^ 4 / 4) * oscillatoryTailPhaseDeriv s := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    have h := hprod s (by simpa [Set.uIcc_of_le hLa] using hs)
    change oscillatoryTailIntegrand s = -((s ^ 4 / 4) * oscillatoryTailPhaseDeriv s)
    rw [h]
    simp
  rw [hneg, hparts]
  ring

private theorem oscillatoryTail_boundary_bound {s : ℝ} (_hs : 0 ≤ s) :
    |(s ^ 4 / 4) * oscillatoryTailPhase s| ≤ s ^ 4 / 4 := by
  have hcoef : 0 ≤ s ^ 4 / 4 := by positivity
  calc
    |(s ^ 4 / 4) * oscillatoryTailPhase s| = (s ^ 4 / 4) * |oscillatoryTailPhase s| := by
      rw [abs_mul, abs_of_nonneg hcoef]
    _ ≤ (s ^ 4 / 4) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hcoef
    _ = s ^ 4 / 4 := by ring

private theorem oscillatoryTail_remainder_bound {a L : ℝ} (ha : 0 < a) (hLa : a ≤ L) :
    |∫ s in a..L, s ^ 3 * oscillatoryTailPhase s| ≤ L ^ 4 := by
  rw [intervalIntegral.integral_of_le hLa]
  calc
    |∫ s in Ioc a L, s ^ 3 * oscillatoryTailPhase s| =
        ‖∫ s in Ioc a L, s ^ 3 * oscillatoryTailPhase s‖ := by rw [Real.norm_eq_abs]
    _ ≤ L ^ 3 * (volume (Ioc a L)).toReal :=
      norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (by
        intro s hs
        have hs0 : 0 < s := lt_trans ha hs.1
        calc
          ‖s ^ 3 * oscillatoryTailPhase s‖ = s ^ 3 * |oscillatoryTailPhase s| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hs0 3)]
          _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
          _ = s ^ 3 := by ring
          _ ≤ L ^ 3 := pow_le_pow_left₀ (le_of_lt hs0) hs.2 3)
    _ = L ^ 3 * (L - a) := by rw [oscillatoryTail_volumeReal_Ioc hLa]
    _ ≤ L ^ 3 * L := by
      have hLpos : 0 < L := lt_of_lt_of_le ha hLa
      apply mul_le_mul_of_nonneg_left
      · linarith
      · exact pow_nonneg hLpos.le 3
    _ = L ^ 4 := by ring

private theorem oscillatoryTail_small_cutoff_bound {a : ℝ} (ha : 0 < a) :
    |∫ s in Ioc 0 a, oscillatoryTailIntegrand s| ≤ a ^ 2 := by
  calc
    |∫ s in Ioc 0 a, oscillatoryTailIntegrand s| =
        ‖∫ s in Ioc 0 a, oscillatoryTailIntegrand s‖ := by rw [Real.norm_eq_abs]
    _ ≤ a * (volume (Ioc 0 a)).toReal :=
      norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
        (fun s hs => oscillatoryTail_integrand_norm_le hs)
    _ = a ^ 2 := by rw [oscillatoryTail_volumeReal_Ioc (a := 0) (b := a) ha.le]; ring

/-- Section (sec:ek-examples). The cutoff is placed at `a = L^4`: integration by parts on `[a,L]`
gives the boundary and remainder bounds, while the interval `(0,a]` is bounded directly by the
cosine envelope. -/
theorem oscillatory_tail :
    ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L < L₀ →
      IntegrableOn (fun s : ℝ => s * Real.cos (2 * (s ^ 2)⁻¹)) (Set.Ioc 0 L) ∧
        |∫ s in Set.Ioc 0 L, s * Real.cos (2 * (s ^ 2)⁻¹)| ≤ C * L ^ 4 := by
  refine ⟨1, 3, by norm_num, by norm_num, ?_⟩
  intro L hL hLlt
  change IntegrableOn oscillatoryTailIntegrand (Ioc 0 L) volume ∧
      |∫ s in Ioc 0 L, oscillatoryTailIntegrand s| ≤ 3 * L ^ 4
  refine ⟨oscillatoryTail_integrand_integrableOn L, ?_⟩
  let a : ℝ := L ^ 4
  have hLle : L ≤ 1 := le_of_lt hLlt
  have ha : 0 < a := by dsimp [a]; positivity
  have hLa : a ≤ L := by
    dsimp [a]
    have hL3 : L ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hL) hLle
    calc
      L ^ 4 = L ^ 3 * L := by ring
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right hL3 (le_of_lt hL)
      _ = L := by ring
  have hSmallInt : IntegrableOn oscillatoryTailIntegrand (Ioc 0 a) volume :=
    (oscillatoryTail_integrand_integrableOn L).mono_set (by
      intro s hs
      exact ⟨hs.1, le_trans hs.2 hLa⟩)
  have hTailInt : IntegrableOn oscillatoryTailIntegrand (Ioc a L) volume :=
    (oscillatoryTail_integrand_integrableOn L).mono_set (by
      intro s hs
      exact ⟨lt_trans ha hs.1, hs.2⟩)
  have h0a : IntervalIntegrable oscillatoryTailIntegrand volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2 hSmallInt
  have haL : IntervalIntegrable oscillatoryTailIntegrand volume a L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLa).2 hTailInt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0a haL
  have hdecomp : (∫ s in Ioc 0 L, oscillatoryTailIntegrand s) =
      (∫ s in Ioc 0 a, oscillatoryTailIntegrand s) +
        ∫ s in Ioc a L, oscillatoryTailIntegrand s := by
    rw [← intervalIntegral.integral_of_le hL.le,
      ← intervalIntegral.integral_of_le ha.le,
      ← intervalIntegral.integral_of_le hLa]
    exact hsplit.symm
  have htailFormula := oscillatoryTail_cutoff_formula ha hLa
  have htailBound := oscillatoryTail_remainder_bound ha hLa
  have hsmallBound := oscillatoryTail_small_cutoff_bound ha
  have hlowBound := oscillatoryTail_boundary_bound (le_of_lt ha)
  have hhighBound := oscillatoryTail_boundary_bound (le_of_lt hL)
  have hLpow : ∀ n : ℕ, L ^ n ≤ 1 := fun n => pow_le_one₀ (le_of_lt hL) hLle
  have hsmall : a ^ 2 ≤ L ^ 4 := by
    dsimp [a]
    calc
      (L ^ 4) ^ 2 = L ^ 4 * L ^ 4 := by ring
      _ ≤ 1 * L ^ 4 := mul_le_mul_of_nonneg_right (hLpow 4) (by positivity)
      _ = L ^ 4 := by ring
  have hboundaryLow : |a ^ 4 / 4 * oscillatoryTailPhase a| ≤ L ^ 4 / 4 := by
    calc
      |a ^ 4 / 4 * oscillatoryTailPhase a| ≤ a ^ 4 / 4 := hlowBound
      _ ≤ L ^ 4 / 4 := by
        dsimp [a]
        have hpow : L ^ 12 ≤ 1 := hLpow 12
        have hnum : (L ^ 4) ^ 4 ≤ L ^ 4 := by
          calc
            (L ^ 4) ^ 4 = L ^ 4 * L ^ 12 := by ring
            _ ≤ L ^ 4 * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = L ^ 4 := by ring
        exact (div_le_div_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ 4))
  have hboundaryHigh : |L ^ 4 / 4 * oscillatoryTailPhase L| ≤ L ^ 4 / 4 := by
    exact hhighBound
  have htail : |∫ s in Ioc a L, oscillatoryTailIntegrand s| ≤ (3 / 2) * L ^ 4 := by
    rw [← intervalIntegral.integral_of_le hLa]
    rw [htailFormula]
    have hAB :
        |a ^ 4 / 4 * oscillatoryTailPhase a - L ^ 4 / 4 * oscillatoryTailPhase L| ≤
          |a ^ 4 / 4 * oscillatoryTailPhase a| + |L ^ 4 / 4 * oscillatoryTailPhase L| := by
      calc
        |a ^ 4 / 4 * oscillatoryTailPhase a - L ^ 4 / 4 * oscillatoryTailPhase L| ≤
            |a ^ 4 / 4 * oscillatoryTailPhase a - 0| +
              |0 - L ^ 4 / 4 * oscillatoryTailPhase L| :=
          abs_sub_le (a ^ 4 / 4 * oscillatoryTailPhase a) 0
            (L ^ 4 / 4 * oscillatoryTailPhase L)
        _ = |a ^ 4 / 4 * oscillatoryTailPhase a| +
              |L ^ 4 / 4 * oscillatoryTailPhase L| := by simp
    calc
      |a ^ 4 / 4 * oscillatoryTailPhase a - L ^ 4 / 4 * oscillatoryTailPhase L +
          ∫ s in a..L, s ^ 3 * oscillatoryTailPhase s|
          ≤ |a ^ 4 / 4 * oscillatoryTailPhase a| +
            |L ^ 4 / 4 * oscillatoryTailPhase L| +
              |∫ s in a..L, s ^ 3 * oscillatoryTailPhase s| := by
        calc
          _ ≤ |a ^ 4 / 4 * oscillatoryTailPhase a - L ^ 4 / 4 * oscillatoryTailPhase L| +
              |∫ s in a..L, s ^ 3 * oscillatoryTailPhase s| := abs_add_le _ _
          _ ≤ |a ^ 4 / 4 * oscillatoryTailPhase a| +
              |L ^ 4 / 4 * oscillatoryTailPhase L| +
              |∫ s in a..L, s ^ 3 * oscillatoryTailPhase s| :=
                add_le_add hAB (le_refl _)
      _ ≤ L ^ 4 / 4 + L ^ 4 / 4 + L ^ 4 := by
        exact add_le_add (add_le_add hboundaryLow hboundaryHigh) htailBound
      _ = (3 / 2) * L ^ 4 := by ring
  have hdecomp_bound :
      |∫ s in Ioc 0 L, oscillatoryTailIntegrand s| ≤ L ^ 4 + (3 / 2) * L ^ 4 := by
    calc
      _ = |(∫ s in Ioc 0 a, oscillatoryTailIntegrand s) +
            (∫ s in Ioc a L, oscillatoryTailIntegrand s)| := by rw [hdecomp]
      _ ≤ |∫ s in Ioc 0 a, oscillatoryTailIntegrand s| +
            |∫ s in Ioc a L, oscillatoryTailIntegrand s| := abs_add_le _ _
      _ ≤ a ^ 2 + (3 / 2) * L ^ 4 := add_le_add hsmallBound htail
      _ ≤ L ^ 4 + (3 / 2) * L ^ 4 := add_le_add hsmall (le_refl _)
  calc
    |∫ s in Ioc 0 L, oscillatoryTailIntegrand s| ≤ L ^ 4 + (3 / 2) * L ^ 4 := hdecomp_bound
    _ = (5 / 2) * L ^ 4 := by ring
    _ ≤ 3 * L ^ 4 := mul_le_mul_of_nonneg_right (by norm_num : (5 / 2 : ℝ) ≤ 3) (by positivity)

end GKEK.Internal.Examples.Defect
