/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Initial-time limit in the positive-part energy estimate
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace GKEK.Internal.Cauchy

private theorem positivePartEnergyInitialLimit_integral
    (T t : ℝ) (ht : 0 < t) (htT : t ≤ T) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    Tendsto (fun n : ℕ => ∫ τ in Ioo (t / ((n + 2 : ℕ) : ℝ)) t, f τ ∂volume) atTop
      (𝓝 (∫ τ in Ioo 0 t, f τ ∂volume)) := by
  let s : ℕ → ℝ := fun n => t / ((n + 2 : ℕ) : ℝ)
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let F : ℕ → ℝ → ℝ := fun n τ => Set.indicator (Ioo (s n) t) f τ
  let G : ℝ → ℝ := Set.indicator (Ioo 0 t) f
  have hsLimit : Tendsto s atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 2)
    change Tendsto (fun n : ℕ => t / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) at h
    exact h
  have hsPos (n : ℕ) : 0 < s n := by
    dsimp [s]
    exact div_pos ht (by positivity)
  have hsLt (n : ℕ) : s n < t := by
    have hden : 1 < ((n + 2 : ℕ) : ℝ) := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      linarith
    dsimp [s]
    rw [div_lt_iff₀ (by positivity)]
    calc
      t = t * 1 := by ring
      _ < t * ((n + 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hden ht
  have hstrip : Ioo 0 t ⊆ Ioo 0 T := by
    rintro x ⟨hx0, hxt⟩
    exact ⟨hx0, hxt.trans_le htT⟩
  have hsub (n : ℕ) : Ioo (s n) t ⊆ Ioo 0 T := by
    rintro x ⟨hxs, hxt⟩
    exact ⟨(hsPos n).trans hxs, hxt.trans_le htT⟩
  have hfμ : Integrable f μ := by
    simpa [μ, IntegrableOn] using hf
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    exact hfμ.aestronglyMeasurable.indicator measurableSet_Ioo
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ τ ∂μ, ‖F n τ‖ ≤ ‖f τ‖ := by
    filter_upwards [] with n
    filter_upwards [] with τ
    change ‖Set.indicator (Ioo (s n) t) f τ‖ ≤ ‖f τ‖
    by_cases hτ : τ ∈ Ioo (s n) t
    · rw [Set.indicator_of_mem hτ]
    · rw [Set.indicator_of_notMem hτ]
      simp
  have hpoint (τ : ℝ) : Tendsto (fun n : ℕ => F n τ) atTop (𝓝 (G τ)) := by
    by_cases hτ : τ ∈ Ioo 0 t
    · rcases hτ with ⟨hτ0, hτt⟩
      have hsτ : ∀ᶠ n : ℕ in atTop, s n < τ := by
        have hmetric := (Metric.tendsto_nhds.mp hsLimit) τ hτ0
        filter_upwards [hmetric] with n hn
        have habs : |s n| < τ := by simpa [Real.dist_eq] using hn
        exact lt_of_le_of_lt (le_abs_self _) habs
      have hmem : ∀ᶠ n : ℕ in atTop, τ ∈ Ioo (s n) t := by
        filter_upwards [hsτ] with n hsn
        exact ⟨hsn, hτt⟩
      have hconst : Tendsto (fun n : ℕ => F n τ) atTop (𝓝 (f τ)) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [hmem] with n hn
        exact (Set.indicator_of_mem hn f).symm
      have hG : G τ = f τ := by
        change Set.indicator (Ioo 0 t) f τ = f τ
        have hτmem : τ ∈ Ioo (0 : ℝ) t := ⟨hτ0, hτt⟩
        exact Set.indicator_of_mem hτmem f
      simpa [hG] using hconst
    · have hτ' : τ ≤ 0 ∨ t ≤ τ := by
        by_cases hτ0 : τ ≤ 0
        · exact Or.inl hτ0
        · right
          have hτ0' : 0 < τ := lt_of_not_ge hτ0
          exact le_of_not_gt (fun hτt => hτ ⟨hτ0', hτt⟩)
      have hnot (n : ℕ) : τ ∉ Ioo (s n) t := by
        rcases hτ' with hτ0 | htτ
        · intro hmem
          exact (not_lt_of_ge hτ0) ((hsPos n).trans hmem.1)
        · intro hmem
          exact (not_lt_of_ge htτ) hmem.2
      have hzero : G τ = 0 := by
        change Set.indicator (Ioo 0 t) f τ = 0
        exact Set.indicator_of_notMem hτ f
      rw [hzero]
      apply tendsto_const_nhds.congr'
      filter_upwards [] with n
      exact (Set.indicator_of_notMem (hnot n) f).symm
  have hDCT : Tendsto (fun n : ℕ => ∫ τ, F n τ ∂μ) atTop (𝓝 (∫ τ, G τ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence
      (bound := fun τ => ‖f τ‖)
      (Filter.Eventually.of_forall hFmeas)
      hbound hfμ.norm (Filter.Eventually.of_forall hpoint)
  have hInt (a : ℝ) (ha : Ioo a t ⊆ Ioo 0 T) :
      (∫ τ, Set.indicator (Ioo a t) f τ ∂μ) = ∫ τ in Ioo a t, f τ ∂volume := by
    calc
      (∫ τ, Set.indicator (Ioo a t) f τ ∂μ) = ∫ τ in Ioo a t, f τ ∂μ :=
        integral_indicator measurableSet_Ioo
      _ = ∫ τ in Ioo a t, f τ ∂volume := by
        change (∫ τ, f τ ∂((volume.restrict (Ioo 0 T)).restrict (Ioo a t))) = _
        rw [Measure.restrict_restrict_of_subset ha]
  have hDCT' := hDCT.congr' (Filter.Eventually.of_forall fun n => hInt (s n) (hsub n))
  have hlim : (∫ τ, G τ ∂μ) = ∫ τ in Ioo 0 t, f τ ∂volume := hInt 0 hstrip
  rw [hlim] at hDCT'
  exact hDCT'

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution) (proof step
for the positive-part energy estimate). The balance on positive-time strips extends to the initial
endpoint by dominated convergence. -/
theorem positivePartEnergyInitialLimit (T c : ℝ) (E D K F : ℝ → ℝ)
    (hE : ContinuousOn E (Icc 0 T))
    (hD : IntegrableOn D (Ioo 0 T) volume)
    (hK : IntegrableOn K (Ioo 0 T) volume)
    (hF : IntegrableOn F (Ioo 0 T) volume)
    (hbalance : ∀ s t, 0 < s → s < t → t ≤ T →
      E t - E s + c * (∫ τ in Ioo s t, D τ ∂volume) +
        (∫ τ in Ioo s t, K τ ∂volume) = ∫ τ in Ioo s t, F τ ∂volume) :
    ∀ t ∈ Icc 0 T,
      E t + c * (∫ τ in Ioo 0 t, D τ ∂volume) +
        (∫ τ in Ioo 0 t, K τ ∂volume) = E 0 + (∫ τ in Ioo 0 t, F τ ∂volume) := by
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  by_cases hzero : t = 0
  · subst t
    simp
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hzero)
  have htT : t ≤ T := ht.2
  let s : ℕ → ℝ := fun n => t / ((n + 2 : ℕ) : ℝ)
  have hsLimit : Tendsto s atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 2)
    change Tendsto (fun n : ℕ => t / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) at h
    exact h
  have hsPos (n : ℕ) : 0 < s n := by
    dsimp [s]
    exact div_pos htpos (by positivity)
  have hsLt (n : ℕ) : s n < t := by
    have hden : 1 < ((n + 2 : ℕ) : ℝ) := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      linarith
    dsimp [s]
    rw [div_lt_iff₀ (by positivity)]
    calc
      t = t * 1 := by ring
      _ < t * ((n + 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hden htpos
  have hDlim := positivePartEnergyInitialLimit_integral T t htpos htT D hD
  have hKlim := positivePartEnergyInitialLimit_integral T t htpos htT K hK
  have hFlim := positivePartEnergyInitialLimit_integral T t htpos htT F hF
  have hsIcc : ∀ n : ℕ, s n ∈ Icc 0 T := by
    intro n
    exact ⟨(hsPos n).le, (hsLt n).le.trans htT⟩
  have hsWithin : Tendsto s atTop (𝓝[Icc 0 T] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hsLimit
      (Filter.Eventually.of_forall hsIcc)
  have hzeroIcc : (0 : ℝ) ∈ Icc 0 T :=
    ⟨le_rfl, le_trans htpos.le htT⟩
  have hElim : Tendsto (fun n : ℕ => E (s n)) atTop (𝓝 (E 0)) :=
    (hE.continuousWithinAt hzeroIcc).tendsto.comp hsWithin
  have hLeft : Tendsto
      (fun n : ℕ => (E t - E (s n)) + c * (∫ τ in Ioo (s n) t, D τ ∂volume) +
        (∫ τ in Ioo (s n) t, K τ ∂volume)) atTop
      (𝓝 ((E t - E 0) + c * (∫ τ in Ioo 0 t, D τ ∂volume) +
        (∫ τ in Ioo 0 t, K τ ∂volume))) := by
    exact ((tendsto_const_nhds.sub hElim).add (tendsto_const_nhds.mul hDlim)).add hKlim
  have hRight : Tendsto
      (fun n : ℕ => ∫ τ in Ioo (s n) t, F τ ∂volume) atTop
      (𝓝 (∫ τ in Ioo 0 t, F τ ∂volume)) := hFlim
  have hEq : (fun n : ℕ => (E t - E (s n)) +
      c * (∫ τ in Ioo (s n) t, D τ ∂volume) +
        (∫ τ in Ioo (s n) t, K τ ∂volume)) =
      (fun n => ∫ τ in Ioo (s n) t, F τ ∂volume) := by
    funext n
    exact hbalance (s n) t (hsPos n) (hsLt n) htT
  rw [← hEq] at hRight
  have hlimEq :
      (E t - E 0) + c * (∫ τ in Ioo 0 t, D τ ∂volume) +
        (∫ τ in Ioo 0 t, K τ ∂volume) = ∫ τ in Ioo 0 t, F τ ∂volume :=
    tendsto_nhds_unique hLeft hRight
  linarith

end GKEK.Internal.Cauchy
