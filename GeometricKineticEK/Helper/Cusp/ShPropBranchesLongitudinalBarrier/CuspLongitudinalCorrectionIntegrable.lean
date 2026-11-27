/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Integrability of the longitudinal barrier correction

The longitudinal barrier step in the proof of Proposition (sh:prop:branches). -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Cusp

/-- Proves the longitudinal barrier step in the proof of Proposition (sh:prop:branches): the
correction density is integrable and nonnegative on the centerline interval. -/
theorem cuspLongitudinalCorrectionIntegrable {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl) {C ε θ K δ : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hθ : 0 < θ) (hK : 0 < K) (hδ : 0 < δ)
    (hδa₁ : δ < control.a₁) (hfcont : ContinuousOn f (Icc 0 δ))
    (hfnonneg : ∀ t ∈ Icc 0 δ, 0 ≤ f t) :
    let j := fun t : ℝ =>
      C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ)) +
        C * (control.F t + control.C_R * K ^ control.b *
          (ε ^ control.b + control.k t ^ control.b)) / (θ * (ε + f t))
    IntervalIntegrable j volume 0 δ ∧ ∀ t ∈ Icc 0 δ, 0 ≤ j t := by
  let j : ℝ → ℝ := fun t =>
    C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ)) +
      C * (control.F t + control.C_R * K ^ control.b *
        (ε ^ control.b + control.k t ^ control.b)) / (θ * (ε + f t))
  let c₁ : ℝ → ℝ := fun t =>
    C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ))
  let c₂ : ℝ → ℝ := fun t => C / (θ * (ε + f t))
  let c₃ : ℝ → ℝ := fun t =>
    C * control.C_R * K ^ control.b * (ε ^ control.b + control.k t ^ control.b) /
      (θ * (ε + f t))
  have hsubset : Icc 0 δ ⊆ Ico 0 control.a₁ := by
    intro t ht
    exact ⟨ht.1, lt_of_le_of_lt ht.2 hδa₁⟩
  have hFboundExists := control.F_locally_bounded (Icc 0 δ) isCompact_Icc hsubset
  obtain ⟨MFraw, hFbound⟩ := hFboundExists
  let MF : ℝ := max MFraw 0
  have hMFnonneg : 0 ≤ MF := le_max_right _ _
  have hFnonneg : ∀ t ∈ Icc 0 δ, 0 ≤ control.F t := by
    intro t ht
    exact control.F_nonneg t (hsubset ht)
  have hFnorm : ∀ t ∈ Icc 0 δ, ‖control.F t‖ ≤ MF := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg t ht)]
    exact (hFbound t ht).trans (le_max_left _ _)
  have hkcont : ContinuousOn control.k (Icc 0 δ) :=
    control.k_locally_lipschitz.continuousOn.mono hsubset
  have hΩcont : ContinuousOn (fun t => ε + f t) (Icc 0 δ) :=
    continuousOn_const.add hfcont
  have hΩpos : ∀ t ∈ Icc 0 δ, 0 < ε + f t := by
    intro t ht
    exact add_pos_of_pos_of_nonneg hε (hfnonneg t ht)
  have hΩpowcont : ContinuousOn (fun t => (ε + f t) ^ (3 / 2 : ℝ)) (Icc 0 δ) :=
    hΩcont.rpow_const (by
      intro t ht
      exact Or.inl (ne_of_gt (hΩpos t ht)))
  have hc₁cont : ContinuousOn c₁ (Icc 0 δ) := by
    dsimp [c₁]
    apply continuousOn_const.div (continuousOn_const.mul hΩpowcont)
    intro t ht
    exact mul_ne_zero (pow_ne_zero _ hθ.ne') (ne_of_gt (Real.rpow_pos_of_pos
      (hΩpos t ht) _))
  have hc₂cont : ContinuousOn c₂ (Icc 0 δ) := by
    dsimp [c₂]
    apply continuousOn_const.div (continuousOn_const.mul hΩcont)
    intro t ht
    exact mul_ne_zero hθ.ne' (ne_of_gt (hΩpos t ht))
  have hkpowcont : ContinuousOn (fun t => control.k t ^ control.b) (Icc 0 δ) :=
    hkcont.rpow_const (by
      intro t ht
      exact Or.inr control.b_pos.le)
  have hnum₃cont : ContinuousOn
      (fun t => C * control.C_R * K ^ control.b *
        (ε ^ control.b + control.k t ^ control.b)) (Icc 0 δ) := by
    exact (continuousOn_const : ContinuousOn
      (fun _ : ℝ => C * control.C_R * K ^ control.b) (Icc 0 δ)).mul
        (continuousOn_const.add hkpowcont)
  have hc₃cont : ContinuousOn c₃ (Icc 0 δ) := by
    dsimp [c₃]
    apply hnum₃cont.div (continuousOn_const.mul hΩcont)
    intro t ht
    exact mul_ne_zero hθ.ne' (ne_of_gt (hΩpos t ht))
  have hzero : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  obtain ⟨M₁raw, hM₁raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.continuousOn.comp hc₁cont (by intro t ht; exact Set.mem_univ _))
  obtain ⟨M₂raw, hM₂raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.continuousOn.comp hc₂cont (by intro t ht; exact Set.mem_univ _))
  obtain ⟨M₃raw, hM₃raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.continuousOn.comp hc₃cont (by intro t ht; exact Set.mem_univ _))
  let M₁ : ℝ := max M₁raw 0
  let M₂ : ℝ := max M₂raw 0
  let M₃ : ℝ := max M₃raw 0
  have hM₁nonneg : 0 ≤ M₁ := le_max_right _ _
  have hM₂nonneg : 0 ≤ M₂ := le_max_right _ _
  have hM₃nonneg : 0 ≤ M₃ := le_max_right _ _
  have hM₁ : ∀ t ∈ Icc 0 δ, ‖c₁ t‖ ≤ M₁ := by
    intro t ht
    have hraw : ‖c₁ t‖ ≤ M₁raw := by
      simpa only [Function.comp_apply, norm_norm] using hM₁raw t ht
    exact hraw.trans (le_max_left _ _)
  have hM₂ : ∀ t ∈ Icc 0 δ, ‖c₂ t‖ ≤ M₂ := by
    intro t ht
    have hraw : ‖c₂ t‖ ≤ M₂raw := by
      simpa only [Function.comp_apply, norm_norm] using hM₂raw t ht
    exact hraw.trans (le_max_left _ _)
  have hM₃ : ∀ t ∈ Icc 0 δ, ‖c₃ t‖ ≤ M₃ := by
    intro t ht
    have hraw : ‖c₃ t‖ ≤ M₃raw := by
      simpa only [Function.comp_apply, norm_norm] using hM₃raw t ht
    exact hraw.trans (le_max_left _ _)
  have hfmeas : Measurable (fun t : Icc 0 δ => f t) :=
    (continuousOn_iff_continuous_domRestrict.mp hfcont).measurable
  have hkmeas : Measurable (fun t : Icc 0 δ => control.k t) :=
    (continuousOn_iff_continuous_domRestrict.mp hkcont).measurable
  have hFmeas : Measurable (fun t : Icc 0 δ => control.F t) := by
    have hinc : Measurable (Set.inclusion hsubset) := measurable_inclusion hsubset
    exact control.F_measurable.comp hinc
  have hΩmeas : Measurable (fun t : Icc 0 δ => ε + f t) :=
    measurable_const.add hfmeas
  have hΩpowmeas : Measurable
      (fun t : Icc 0 δ => (ε + f t) ^ (3 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).measurable.comp hΩmeas
  have hkpowmeas : Measurable (fun t : Icc 0 δ => control.k t ^ control.b) :=
    (Real.continuous_rpow_const control.b_pos.le).measurable.comp hkmeas
  have hnum₂meas : Measurable (fun t : Icc 0 δ => control.F t +
      control.C_R * K ^ control.b * (ε ^ control.b + control.k t ^ control.b)) :=
    hFmeas.add (measurable_const.mul (measurable_const.add hkpowmeas))
  have hnum₃meas : Measurable (fun t : Icc 0 δ => C * control.C_R * K ^ control.b *
      (ε ^ control.b + control.k t ^ control.b)) :=
    measurable_const.mul (measurable_const.add hkpowmeas)
  have hc₁meas : Measurable (fun t : Icc 0 δ => c₁ t) := by
    dsimp [c₁]
    exact (measurable_const.mul measurable_const).div
      (measurable_const.mul hΩpowmeas)
  have hc₂meas : Measurable (fun t : Icc 0 δ => c₂ t) := by
    dsimp [c₂]
    exact measurable_const.div (measurable_const.mul hΩmeas)
  have hc₃meas : Measurable (fun t : Icc 0 δ => c₃ t) := by
    dsimp [c₃]
    exact hnum₃meas.div (measurable_const.mul hΩmeas)
  have hsplit : ∀ t, j t = c₁ t + c₂ t * control.F t + c₃ t := by
    intro t
    dsimp [j, c₁, c₂, c₃]
    ring
  have hjmeas : Measurable (fun t : Icc 0 δ => j t) := by
    dsimp [j]
    exact hc₁meas.add ((measurable_const.mul hnum₂meas).div
      (measurable_const.mul hΩmeas))
  have hjbound : ∀ t ∈ Icc 0 δ, ‖j t‖ ≤ M₁ + M₂ * MF + M₃ := by
    intro t ht
    rw [hsplit]
    calc
      ‖c₁ t + c₂ t * control.F t + c₃ t‖ ≤
          ‖c₁ t + c₂ t * control.F t‖ + ‖c₃ t‖ := norm_add_le _ _
      _ ≤ ‖c₁ t‖ + ‖c₂ t * control.F t‖ + ‖c₃ t‖ := by
        have hsum := norm_add_le (c₁ t) (c₂ t * control.F t)
        have htri := norm_add_le (c₁ t + c₂ t * control.F t) (c₃ t)
        nlinarith
      _ = ‖c₁ t‖ + ‖c₂ t‖ * ‖control.F t‖ + ‖c₃ t‖ := by rw [norm_mul]
      _ ≤ M₁ + M₂ * MF + M₃ := by
        have hprod : ‖c₂ t‖ * ‖control.F t‖ ≤ M₂ * MF :=
          mul_le_mul (hM₂ t ht) (hFnorm t ht) (norm_nonneg _) hM₂nonneg
        linarith [hM₁ t ht, hM₃ t ht, hprod]
  have hasm : AEStronglyMeasurable j (volume.restrict (Icc 0 δ)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hjmeas).aestronglyMeasurable
  have hjInt : IntegrableOn j (Icc 0 δ) volume :=
    IntegrableOn.of_bound measure_Icc_lt_top hasm (M₁ + M₂ * MF + M₃)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hjbound t ht)
  have hjinterval : IntervalIntegrable j volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδ.le).2 hjInt
  have hk_nonneg : ∀ t ∈ Icc 0 δ, 0 ≤ control.k t := by
    intro t ht
    have hzero' : (0 : ℝ) ∈ Ico 0 control.a₁ := ⟨le_rfl, control.a₁_pos⟩
    have hmono := control.k_monotone hzero' (hsubset ht) ht.1
    simpa [control.k_zero] using hmono
  have hj_nonneg : ∀ t ∈ Icc 0 δ, 0 ≤ j t := by
    intro t ht
    have hbase : 0 < ε + f t := hΩpos t ht
    have hden₁ : 0 < θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ) := by
      positivity
    have hden₂ : 0 < θ * (ε + f t) := mul_pos hθ hbase
    have hnum₂ : 0 ≤ control.F t + control.C_R * K ^ control.b *
        (ε ^ control.b + control.k t ^ control.b) := by
      refine add_nonneg (hFnonneg t ht) ?_
      exact mul_nonneg (mul_nonneg control.C_R_nonneg (Real.rpow_nonneg hK.le _))
        (add_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (hk_nonneg t ht) _))
    dsimp [j]
    exact add_nonneg (div_nonneg (mul_nonneg hC.le hε.le) hden₁.le)
      (div_nonneg (mul_nonneg hC.le hnum₂) hden₂.le)
  exact ⟨hjinterval, hj_nonneg⟩

end GKEK.Internal.Cusp
