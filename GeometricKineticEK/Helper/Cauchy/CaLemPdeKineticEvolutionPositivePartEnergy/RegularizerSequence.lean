/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartRegularizer

/-!
# Sequential positive-part regularizers for the energy estimate
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace GKEK.Internal.Cauchy

private theorem positivePartEnergyRegularizerSequenceLimit
    {F : {a : ℝ // 0 < a} → ℝ} {L : ℝ}
    (hF : ∀ η : ℝ, 0 < η → ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ a : {a : ℝ // 0 < a}, a.1 < a₀ → |F a - L| < η)
    (a : ℕ → {a : ℝ // 0 < a})
    (ha : Tendsto (fun n => (a n).1) atTop (𝓝 0)) :
    Tendsto (fun n => F (a n)) atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.2
  intro η hη
  obtain ⟨a₀, ha₀, hclose⟩ := hF η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (Iio_mem_nhds ha₀))
  refine ⟨N, fun n hn => ?_⟩
  have hclose' := hclose (a n) (hN n hn)
  simpa [dist_eq_norm, Real.norm_eq_abs] using hclose'

private theorem positivePartEnergyRegularizerValueBounds
    (a : {a : ℝ // 0 < a}) (r : ℝ) :
    0 ≤ positivePartRegularizer Real.smoothTransition a r ∧
      positivePartRegularizer Real.smoothTransition a r ≤ max r 0 ^ 2 / 2 := by
  let β : ℝ → ℝ := positivePartRegularizer Real.smoothTransition a
  have hprops := positivePartRegularizerProperties Real.smoothTransition
    Real.smoothTransition.contDiff Real.smoothTransition.monotone
    (fun x hx => Real.smoothTransition.zero_of_nonpos hx)
    (fun x hx => Real.smoothTransition.one_of_one_le hx) a
  rcases hprops with ⟨hβC2, _, hβ0, _, hderivBounds, _, _, _, _⟩
  have hβFTC : (∫ s in (0 : ℝ)..r, deriv β s) = β r := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := β) (a := (0 : ℝ)) (b := r)
      (fun s _ =>
        ((hβC2.differentiable (by norm_num)).differentiableAt).hasDerivAt)
      (hβC2.continuous_deriv (by norm_num) |>.intervalIntegrable _ _)
    simpa only [β, hβ0, sub_zero] using hFTC
  by_cases hr : 0 ≤ r
  · have hderivNonneg : ∀ s ∈ Icc (0 : ℝ) r, 0 ≤ deriv β s := by
      intro s hs
      exact (hderivBounds s).1
    have hderivLe : ∀ s ∈ Icc (0 : ℝ) r, deriv β s ≤ s := by
      intro s hs
      simpa [max_eq_left hs.1] using (hderivBounds s).2
    have hβnonneg := intervalIntegral.integral_nonneg (μ := volume) hr hderivNonneg
    have hβupper := intervalIntegral.integral_mono_on (μ := volume) hr
      (hβC2.continuous_deriv (by norm_num) |>.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _) hderivLe
    constructor
    · change 0 ≤ β r
      rw [← hβFTC]
      exact hβnonneg
    · change β r ≤ max r 0 ^ 2 / 2
      calc
        β r = (∫ s in (0 : ℝ)..r, deriv β s) := hβFTC.symm
        _ ≤ ∫ s in (0 : ℝ)..r, s := hβupper
        _ = max r 0 ^ 2 / 2 := by simp [max_eq_left hr]
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have hderivZero : ∀ s, s ≤ 0 → deriv β s = 0 := by
      intro s hs
      have hsmax : max s 0 = 0 := max_eq_right hs
      have hbound := hderivBounds s
      have hnonneg : 0 ≤ deriv β s := hbound.1
      have hnonpos : deriv β s ≤ 0 := by simpa [hsmax] using hbound.2
      exact le_antisymm hnonpos hnonneg
    have hβintZero : (∫ s in (0 : ℝ)..r, deriv β s) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with s hs
      have hs0 : s ≤ 0 := by
        rcases mem_uIoc.mp hs with ⟨_, hsr⟩ | ⟨_, hs0⟩
        · exact hsr.trans hr'
        · exact hs0
      exact hderivZero s hs0
    constructor
    · change 0 ≤ β r
      rw [← hβFTC, hβintZero]
    · change β r ≤ max r 0 ^ 2 / 2
      rw [← hβFTC, hβintZero, max_eq_right hr']
      norm_num

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the
sequential smooth approximation and its bounds and pointwise limits used in the positive-part energy
proof. -/
theorem positivePartEnergyRegularizerSequence :
    ∃ β : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ 2 (β n)) ∧
      (∀ n r, 0 ≤ β n r ∧ β n r ≤ max r 0 ^ 2 / 2 ∧
        0 ≤ deriv (β n) r ∧ deriv (β n) r ≤ max r 0 ∧
        0 ≤ deriv (deriv (β n)) r ∧ deriv (deriv (β n)) r ≤ 1) ∧
      (∀ r, Tendsto (fun n => β n r) atTop (𝓝 (max r 0 ^ 2 / 2)) ∧
        Tendsto (fun n => deriv (β n) r) atTop (𝓝 (max r 0)) ∧
        Tendsto (fun n => deriv (deriv (β n)) r) atTop
          (𝓝 (if 0 < r then 1 else 0))) := by
  let a : ℕ → {a : ℝ // 0 < a} := fun n =>
    ⟨1 / ((n : ℝ) + 1), by positivity⟩
  let β : ℕ → ℝ → ℝ := fun n =>
    positivePartRegularizer Real.smoothTransition (a n)
  have ha : Tendsto (fun n => (a n).1) atTop (𝓝 0) := by
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hprops := positivePartRegularizerProperties Real.smoothTransition
    Real.smoothTransition.contDiff Real.smoothTransition.monotone
    (fun x hx => Real.smoothTransition.zero_of_nonpos hx)
    (fun x hx => Real.smoothTransition.one_of_one_le hx) ⟨1, by norm_num⟩
  rcases hprops with
    ⟨_, _, _, _, _, _, hβlim, hderivlim, hsecondlim⟩
  refine ⟨β, ?_, ?_, ?_⟩
  · intro n
    have hn := positivePartRegularizerProperties Real.smoothTransition
      Real.smoothTransition.contDiff Real.smoothTransition.monotone
      (fun x hx => Real.smoothTransition.zero_of_nonpos hx)
      (fun x hx => Real.smoothTransition.one_of_one_le hx) (a n)
    simpa [β] using hn.1
  · intro n r
    have hn := positivePartRegularizerProperties Real.smoothTransition
      Real.smoothTransition.contDiff Real.smoothTransition.monotone
      (fun x hx => Real.smoothTransition.zero_of_nonpos hx)
      (fun x hx => Real.smoothTransition.one_of_one_le hx) (a n)
    have hvalue := positivePartEnergyRegularizerValueBounds (a n) r
    have hderiv := hn.2.2.2.2.1 r
    have hsecond := hn.2.2.2.2.2.1 r
    simpa only [β] using ⟨hvalue.1, hvalue.2, hderiv.1, hderiv.2,
      hsecond.1, hsecond.2⟩
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · apply positivePartEnergyRegularizerSequenceLimit
        (F := fun a => positivePartRegularizer Real.smoothTransition a r)
        (L := max r 0 ^ 2 / 2) (hβlim r) a ha
    · apply positivePartEnergyRegularizerSequenceLimit
        (F := fun a => deriv (positivePartRegularizer Real.smoothTransition a) r)
        (L := max r 0) (hderivlim r) a ha
    · apply positivePartEnergyRegularizerSequenceLimit
        (F := fun a => deriv (deriv (positivePartRegularizer Real.smoothTransition a)) r)
        (L := if 0 < r then 1 else 0) (hsecondlim r) a ha

end GKEK.Internal.Cauchy
