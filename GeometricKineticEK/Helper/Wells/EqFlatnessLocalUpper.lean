/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqFlatnessSubsolutions
public import GeometricKineticEK.Helper.Wells.LemKineticUpper

/-! # Uniform local supremum bound for finite-penalty errors -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

private theorem flatnessLocalUpper_eLpNorm_toReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, |f x| ^ 2 ∂μ) := by
  have hform : eLpNorm f 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, |f x| ^ 2 ∂μ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    congr 1
    norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
  rw [hform, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private theorem flatnessLocalUpper_terminal_closed {d : ℕ}
    (A : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) :
    IsClosed A.1 := by
  obtain ⟨Ω, -, hA⟩ := A.2
  rw [hA]
  exact isClosed_closure

set_option linter.style.haveILetI false in
set_option linter.style.longLine false in
/-- Equation (eq:flatness-local-upper). The continuous finite-penalty errors obey the same local
upper bound on both neighborhoods, with constants uniform in the penalty parameter. -/
theorem flatness_local_upper {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam lam₀ : ℝ) (hγ : 0 < γ)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfKa : ∀ x ∈ connectedComponentIn
      {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk q_a 0), f x = 1)
    (hfKb : ∀ x ∈ connectedComponentIn
      {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk q_b 0), f x = 0)
    (Kf : Set (GKEK.Phase d)) (hKf_compact : IsCompact Kf)
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (hKf_deriv : ∀ n : ℕ, 0 < n →
      tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf)
    (Va Vb VaTilde VbTilde : Set (GKEK.Phase d))
    (hVa : IsOpen Va ∧ Bornology.IsBounded Va ∧ closure Va ⊆ VaTilde)
    (hVb : IsOpen Vb ∧ Bornology.IsBounded Vb ∧ closure Vb ⊆ VbTilde)
    (hVaTilde : IsOpen VaTilde ∧ Bornology.IsBounded VaTilde)
    (hVbTilde : IsOpen VbTilde ∧ Bornology.IsBounded VbTilde)
    (hA_outer : A.1 ⊆ VaTilde) (hB_outer : B.1 ⊆ VbTilde)
    (hfVa : ∀ x ∈ VaTilde, f x = 1) (hfVb : ∀ x ∈ VbTilde, f x = 0)
    (hlam₀ : lam₀ = max (sSup (GKEK.ham U '' VaTilde))
      (sSup (GKEK.ham U '' VbTilde)) ∧ lam₀ < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ k : ℝ, 1 ≤ k →
        let wa := fun x => 1 - GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1 x
        let wb := GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1
        MemLp wa 2 (volume.restrict VaTilde) ∧
        MemLp wb 2 (volume.restrict VbTilde) ∧
        (∀ x ∈ Va, wa x ≤ C * ε ^ (-(3 * (d : ℝ) / 2)) *
          (eLpNorm wa 2 (volume.restrict VaTilde)).toReal) ∧
        ∀ x ∈ Vb, wb x ≤ C * ε ^ (-(3 * (d : ℝ) / 2)) *
          (eLpNorm wb 2 (volume.restrict VbTilde)).toReal := by
  classical
  have hU_lip : LocallyLipschitz U := hStanding.lip
  have hVa_compact : IsCompact (closure Va) := hVa.2.1.isCompact_closure
  have hVb_compact : IsCompact (closure Vb) := hVb.2.1.isCompact_closure
  obtain ⟨Ca, hCa, εa, hεa, hεale, hUpperA⟩ :=
    kinetic_upper U hU_lip γ hγ Va VaTilde hVa.1 hVaTilde.1 hVa.2.1
      hVaTilde.2 hVa_compact hVa.2.2
  obtain ⟨Cb, hCb, εb, hεb, hεble, hUpperB⟩ :=
    kinetic_upper U hU_lip γ hγ Vb VbTilde hVb.1 hVbTilde.1 hVb.2.1
      hVbTilde.2 hVb_compact hVb.2.2
  refine ⟨max Ca Cb, le_trans hCa (le_max_left _ _), min εa εb,
    lt_min hεa hεb, (min_le_left _ _).trans hεale, ?_⟩
  intro ε hε hεsmall k hk
  let hstar : GKEK.Phase d → ℝ :=
    GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1
  let wa : GKEK.Phase d → ℝ := fun x => 1 - hstar x
  let wb : GKEK.Phase d → ℝ := hstar
  have hk' : 1 ≤ k := hk
  have hsub := flatness_subsolutions hd U q_a q_b hStanding γ lam lam₀ hγ hlam
    A B hAB r_a r_b hra hrb hA_ball hB_ball hA_well hB_well f hf_smooth hf_compact
    hf_range hfKa hfKb Kf hKf_compact hKf_high hKf_deriv Va Vb VaTilde VbTilde hVa hVb
    hVaTilde hVbTilde hA_outer hB_outer hfVa hfVb hlam₀ ε k hε hk'
  dsimp [hstar, wa, wb] at hsub
  rcases hsub with ⟨_, hrange, hcont, hwa_cont, hwb_cont, hEqA, hEqB,
    hwaSob, hwbSob, hwaTop, hwbTop⟩
  have hAclosed : IsClosed A.1 := flatnessLocalUpper_terminal_closed A
  have hBclosed : IsClosed B.1 := flatnessLocalUpper_terminal_closed B
  let κa : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x
  let κb : GKEK.Phase d → ℝ := fun x =>
    k * B.1.indicator (fun _ => (1 : ℝ)) x
  have hκa_meas : Measurable κa := by
    dsimp [κa]
    exact measurable_const.mul (measurable_const.indicator hAclosed.measurableSet)
  have hκb_meas : Measurable κb := by
    dsimp [κb]
    exact measurable_const.mul (measurable_const.indicator hBclosed.measurableSet)
  have hκaBound : GKEK.EssentiallyBoundedOn volume VaTilde κa := by
    change MemLp κa (⊤ : ℝ≥0∞) (volume.restrict VaTilde)
    refine memLp_top_of_bound (hκa_meas.aestronglyMeasurable.restrict) k
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · by_cases hx : x ∈ A.1
      · simp [κa, hx]
        linarith
      · simp [κa, hx]
        linarith
    · by_cases hx : x ∈ A.1
      · simp [κa, hx]
      · simp [κa, hx]
        linarith
  have hκbBound : GKEK.EssentiallyBoundedOn volume VbTilde κb := by
    change MemLp κb (⊤ : ℝ≥0∞) (volume.restrict VbTilde)
    refine memLp_top_of_bound (hκb_meas.aestronglyMeasurable.restrict) k
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · by_cases hx : x ∈ B.1
      · simp [κb, hx]
        linarith
      · simp [κb, hx]
        linarith
    · by_cases hx : x ∈ B.1
      · simp [κb, hx]
      · simp [κb, hx]
        linarith
  have hκaNonneg : ∀ᵐ x ∂(volume.restrict VaTilde), 0 ≤ κa x := by
    filter_upwards with x
    by_cases hx : x ∈ A.1
    · simp [κa, hx]
      linarith
    · simp [κa, hx]
  have hκbNonneg : ∀ᵐ x ∂(volume.restrict VbTilde), 0 ≤ κb x := by
    filter_upwards with x
    by_cases hx : x ∈ B.1
    · simp [κb, hx]
      linarith
    · simp [κb, hx]
  have hwaNonneg : ∀ᵐ x ∂(volume.restrict VaTilde), 0 ≤ wa x := by
    filter_upwards with x
    exact sub_nonneg.mpr (hrange x).2
  have hwbNonneg : ∀ᵐ x ∂(volume.restrict VbTilde), 0 ≤ wb x := by
    filter_upwards with x
    exact (hrange x).1
  have hVaFinite : volume VaTilde < (⊤ : ℝ≥0∞) := hVaTilde.2.measure_lt_top
  have hVbFinite : volume VbTilde < (⊤ : ℝ≥0∞) := hVbTilde.2.measure_lt_top
  letI instWellsEqFlatnessLocalUpperFiniteVa : IsFiniteMeasure
      (volume.restrict VaTilde) :=
    (MeasureTheory.isFiniteMeasure_restrict).2 hVaFinite.ne
  letI instWellsEqFlatnessLocalUpperFiniteVb : IsFiniteMeasure
      (volume.restrict VbTilde) :=
    (MeasureTheory.isFiniteMeasure_restrict).2 hVbFinite.ne
  have hwaL2 : MemLp wa (2 : ℝ≥0∞) (volume.restrict VaTilde) := by
    change MemLp wa (⊤ : ℝ≥0∞) (volume.restrict VaTilde) at hwaTop
    exact hwaTop.mono_exponent (by norm_num)
  have hwbL2 : MemLp wb (2 : ℝ≥0∞) (volume.restrict VbTilde) := by
    change MemLp wb (⊤ : ℝ≥0∞) (volume.restrict VbTilde) at hwbTop
    exact hwbTop.mono_exponent (by norm_num)
  have hUpperA' := hUpperA κa wa hκaBound hwaTop hκaNonneg hwaNonneg hwaSob
  have hUpperB' := hUpperB κb wb hκbBound hwbTop hκbNonneg hwbNonneg hwbSob
  have hεa_small : ε ≤ εa := (lt_of_lt_of_le hεsmall (min_le_left _ _)).le
  have hεb_small : ε ≤ εb := (lt_of_lt_of_le hεsmall (min_le_right _ _)).le
  have hEqA' : GKEK.WeakNegativeGeneratorEquationOn .adjoint VaTilde U γ ε wa
      (fun x => -κa x * wa x) := by
    convert hEqA using 1
    ext x
    dsimp [κa]
    ring
  have hEqB' : GKEK.WeakNegativeGeneratorEquationOn .adjoint VbTilde U γ ε wb
      (fun x => -κb x * wb x) := by
    convert hEqB using 1
    ext x
    dsimp [κb]
    ring
  obtain ⟨_, hPointA⟩ := hUpperA' ε hε hεa_small hEqA'
  obtain ⟨_, hPointB⟩ := hUpperB' ε hε hεb_small hEqB'
  have hnormA : (eLpNorm wa (2 : ℝ≥0∞) (volume.restrict VaTilde)).toReal =
      Real.sqrt (∫ x in VaTilde, wa x ^ 2 ∂volume) := by
    simpa [Real.norm_eq_abs, sq_abs] using flatnessLocalUpper_eLpNorm_toReal hwaL2
  have hnormB : (eLpNorm wb (2 : ℝ≥0∞) (volume.restrict VbTilde)).toReal =
      Real.sqrt (∫ x in VbTilde, wb x ^ 2 ∂volume) := by
    simpa [Real.norm_eq_abs, sq_abs] using flatnessLocalUpper_eLpNorm_toReal hwbL2
  refine ⟨hwaL2, hwbL2, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ VaTilde := hVa.2.2 (subset_closure hx)
    have hbound := hPointA wa hwa_cont.continuousOn Filter.EventuallyEq.rfl x hx
    change wa x ≤ max Ca Cb * ε ^ (-(3 * (d : ℝ) / 2)) *
      (eLpNorm wa (2 : ℝ≥0∞) (volume.restrict VaTilde)).toReal
    rw [hnormA]
    calc
      wa x ≤ Ca * ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.sqrt (∫ y in VaTilde, wa y ^ 2 ∂volume) := hbound
      _ = Ca * (ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.sqrt (∫ y in VaTilde, wa y ^ 2 ∂volume)) := by ring
      _ ≤ max Ca Cb * (ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.sqrt (∫ y in VaTilde, wa y ^ 2 ∂volume)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max Ca Cb * ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.sqrt (∫ y in VaTilde, wa y ^ 2 ∂volume) := by ring
  · intro x hx
    have hx' : x ∈ VbTilde := hVb.2.2 (subset_closure hx)
    have hbound := hPointB wb hwb_cont.continuousOn Filter.EventuallyEq.rfl x hx
    change wb x ≤ max Ca Cb * ε ^ (-(3 * (d : ℝ) / 2)) *
      (eLpNorm wb (2 : ℝ≥0∞) (volume.restrict VbTilde)).toReal
    rw [hnormB]
    calc
      wb x ≤ Cb * ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.sqrt (∫ y in VbTilde, wb y ^ 2 ∂volume) := hbound
      _ = Cb * (ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.sqrt (∫ y in VbTilde, wb y ^ 2 ∂volume)) := by ring
      _ ≤ max Ca Cb * (ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.sqrt (∫ y in VbTilde, wb y ^ 2 ∂volume)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = max Ca Cb * ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.sqrt (∫ y in VbTilde, wb y ^ 2 ∂volume) := by ring

end GKEK.Internal.Wells

end
