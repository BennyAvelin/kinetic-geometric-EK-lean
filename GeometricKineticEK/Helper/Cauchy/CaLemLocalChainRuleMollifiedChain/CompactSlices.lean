/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase

/-!
# Compactly supported representatives and time slices for the mollified chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- Compact-slice input representatives for the mollified chain step in the proof of Lemma
(ca:lem:local-chain-rule) (supporting). -/
theorem localChainCompactInputSlices {d : ℕ} (T : Set ℝ) (P : Set (Phase d))
    (hT : IsCompact T) (hP : IsCompact P) (u s : ℝ × Phase d → ℝ)
    (hu : MemLp u 2 (volume.restrict (T ×ˢ P)))
    (hs : MemLp s 2 (volume.restrict (T ×ˢ P))) :
    ∃ f g : ℝ × Phase d → ℝ,
      Measurable f ∧ Measurable g ∧
      Function.support f ⊆ T ×ˢ P ∧ Function.support g ⊆ T ×ˢ P ∧
      (∀ᵐ t ∂(volume.restrict T), ∀ᵐ y ∂(volume.restrict P),
        f (t, y) = u (t, y) ∧ g (t, y) = s (t, y)) ∧
      (∀ t, Integrable (fun y => f (t, y)) volume ∧
        Integrable (fun y => g (t, y)) volume) ∧
      ∃ M : ℝ → ℝ,
        Measurable M ∧ (∀ t, 0 ≤ M t) ∧ Integrable M volume ∧ MemLp M 2 volume ∧
          ∀ t, (∫ y, ‖f (t, y)‖ ∂volume) + (∫ y, ‖g (t, y)‖ ∂volume) ≤ M t := by
  classical
  let S : Set (ℝ × Phase d) := T ×ˢ P
  let μ : Measure (ℝ × Phase d) := (volume.prod volume).restrict S
  let f₀ : ℝ × Phase d → ℝ := fun z =>
    if z ∈ S then hu.aestronglyMeasurable.mk u z else 0
  let g₀ : ℝ × Phase d → ℝ := fun z =>
    if z ∈ S then hs.aestronglyMeasurable.mk s z else 0
  have hSmeas : MeasurableSet S := by
    exact hT.measurableSet.prod hP.measurableSet
  have hf₀meas : Measurable f₀ := by
    exact Measurable.ite hSmeas hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      measurable_const
  have hg₀meas : Measurable g₀ := by
    exact Measurable.ite hSmeas hs.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      measurable_const
  have hf₀support : Function.support f₀ ⊆ S := by
    intro z hz
    by_contra hzS
    have hz0 : f₀ z = 0 := by simp [f₀, hzS]
    exact (Function.mem_support.mp hz) hz0
  have hg₀support : Function.support g₀ ⊆ S := by
    intro z hz
    by_contra hzS
    have hz0 : g₀ z = 0 := by simp [g₀, hzS]
    exact (Function.mem_support.mp hz) hz0
  have hμS : ∀ᵐ z ∂μ, z ∈ S := by
    exact ae_restrict_mem hSmeas
  have huMk : ∀ᵐ z ∂μ, u z = hu.aestronglyMeasurable.mk u z :=
    hu.aestronglyMeasurable.ae_eq_mk
  have hsMk : ∀ᵐ z ∂μ, s z = hs.aestronglyMeasurable.mk s z :=
    hs.aestronglyMeasurable.ae_eq_mk
  have hf₀eq : f₀ =ᵐ[μ] u := by
    filter_upwards [hμS, huMk] with z hzS hEq
    simp [f₀, hzS, hEq]
  have hg₀eq : g₀ =ᵐ[μ] s := by
    filter_upwards [hμS, hsMk] with z hzS hEq
    simp [g₀, hzS, hEq]
  have huSq : Integrable (fun z => ‖u z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hsSq : Integrable (fun z => ‖s z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).1 hs
  have hf₀SqEq : (fun z => ‖u z‖ ^ 2) =ᵐ[μ] (fun z => ‖f₀ z‖ ^ 2) := by
    filter_upwards [hf₀eq.symm] with z hz
    simp [hz]
  have hg₀SqEq : (fun z => ‖s z‖ ^ 2) =ᵐ[μ] (fun z => ‖g₀ z‖ ^ 2) := by
    filter_upwards [hg₀eq.symm] with z hz
    simp [hz]
  have hf₀Sq : Integrable (fun z => ‖f₀ z‖ ^ 2) μ := by
    exact huSq.congr hf₀SqEq
  have hg₀Sq : Integrable (fun z => ‖g₀ z‖ ^ 2) μ := by
    exact hsSq.congr hg₀SqEq
  have hf₀SqFull : Integrable (fun z => ‖f₀ z‖ ^ 2) (volume.prod volume) := by
    exact (integrableOn_iff_integrable_of_support_subset (by
      intro z hz
      by_contra hzS
      have hz0 : f₀ z = 0 := by simp [f₀, hzS]
      exact (Function.mem_support.mp hz) (by simp [hz0]))).mp hf₀Sq
  have hg₀SqFull : Integrable (fun z => ‖g₀ z‖ ^ 2) (volume.prod volume) := by
    exact (integrableOn_iff_integrable_of_support_subset (by
      intro z hz
      by_contra hzS
      have hz0 : g₀ z = 0 := by simp [g₀, hzS]
      exact (Function.mem_support.mp hz) (by simp [hz0]))).mp hg₀Sq
  have hf₀Sections : ∀ᵐ t ∂volume, Integrable (fun y => ‖f₀ (t, y)‖ ^ 2) volume :=
    hf₀SqFull.prod_right_ae
  have hg₀Sections : ∀ᵐ t ∂volume, Integrable (fun y => ‖g₀ (t, y)‖ ^ 2) volume :=
    hg₀SqFull.prod_right_ae
  let bad₀ : Set ℝ := {t | ¬ (Integrable (fun y => ‖f₀ (t, y)‖ ^ 2) volume ∧
    Integrable (fun y => ‖g₀ (t, y)‖ ^ 2) volume)}
  have hbad₀null : volume bad₀ = 0 := by
    apply ae_iff.mp
    filter_upwards [hf₀Sections.and hg₀Sections] with t ht
    simpa [bad₀] using ht
  let bad : Set ℝ := toMeasurable volume bad₀
  have hbadMeas : MeasurableSet bad := measurableSet_toMeasurable volume bad₀
  have hbadNull : volume bad = 0 := by
    simp [bad, hbad₀null]
  have hbad₀subset : bad₀ ⊆ bad := subset_toMeasurable volume bad₀
  let f : ℝ × Phase d → ℝ := fun z => if z.1 ∈ bad then 0 else f₀ z
  let g : ℝ × Phase d → ℝ := fun z => if z.1 ∈ bad then 0 else g₀ z
  have hfmeas : Measurable f := by
    exact Measurable.ite (hbadMeas.preimage measurable_fst) measurable_const hf₀meas
  have hgmeas : Measurable g := by
    exact Measurable.ite (hbadMeas.preimage measurable_fst) measurable_const hg₀meas
  have hfsupport : Function.support f ⊆ S := by
    intro z hz
    by_contra hzS
    have hz0 : f z = 0 := by simp [f, f₀, hzS]
    exact (Function.mem_support.mp hz) hz0
  have hgsupport : Function.support g ⊆ S := by
    intro z hz
    by_contra hzS
    have hz0 : g z = 0 := by simp [g, g₀, hzS]
    exact (Function.mem_support.mp hz) hz0
  have hbadμ : μ {z : ℝ × Phase d | z.1 ∈ bad} = 0 := by
    change ((volume.prod volume).restrict S) (Prod.fst ⁻¹' bad) = 0
    rw [Measure.restrict_apply (hbadMeas.preimage measurable_fst)]
    change (volume.prod volume) ((Prod.fst ⁻¹' bad) ∩ S) = 0
    apply le_antisymm
    · calc
        (volume.prod volume) ((Prod.fst ⁻¹' bad) ∩ S) ≤
            (volume.prod volume) (bad ×ˢ P) := by
              apply measure_mono
              rintro z ⟨hzbad, hzS⟩
              exact ⟨hzbad, hzS.2⟩
        _ = volume bad * volume P := by rw [Measure.prod_prod]
        _ = 0 := by simp [hbadNull]
    · exact bot_le
  have hbadAE : ∀ᵐ z ∂μ, z.1 ∉ bad := by
    rw [ae_iff]
    simpa only [not_not] using hbadμ
  have hbadProdFull :
      (volume.prod volume) (Prod.fst ⁻¹' bad : Set (ℝ × Phase d)) = 0 := by
    rw [show (Prod.fst ⁻¹' bad : Set (ℝ × Phase d)) =
        bad ×ˢ (Set.univ : Set (Phase d)) by ext z; simp]
    rw [Measure.prod_prod]
    simp [hbadNull]
  have hbadAEFull : ∀ᵐ z : ℝ × Phase d ∂(volume.prod volume), z.1 ∉ bad := by
    rw [ae_iff]
    rw [show ({z : ℝ × Phase d | ¬ z.1 ∉ bad} : Set (ℝ × Phase d)) =
        Prod.fst ⁻¹' bad by ext z; simp]
    exact hbadProdFull
  have hfeq : f =ᵐ[μ] u := by
    filter_upwards [hf₀eq, hbadAE] with z hz₀ hzbad
    simpa [f, hzbad] using hz₀
  have hgeq : g =ᵐ[μ] s := by
    filter_upwards [hg₀eq, hbadAE] with z hz₀ hzbad
    simpa [g, hzbad] using hz₀
  have hfEqFull : (fun z => ‖f₀ z‖ ^ 2) =ᵐ[volume.prod volume]
      (fun z => ‖f z‖ ^ 2) := by
    filter_upwards [hbadAEFull] with z hz
    simp [f, hz]
  have hgEqFull : (fun z => ‖g₀ z‖ ^ 2) =ᵐ[volume.prod volume]
      (fun z => ‖g z‖ ^ 2) := by
    filter_upwards [hbadAEFull] with z hz
    simp [g, hz]
  have hfSqFull : Integrable (fun z => ‖f z‖ ^ 2) (volume.prod volume) :=
    hf₀SqFull.congr hfEqFull
  have hgSqFull : Integrable (fun z => ‖g z‖ ^ 2) (volume.prod volume) :=
    hg₀SqFull.congr hgEqFull
  have hfSqSection (t : ℝ) : Integrable (fun y => ‖f (t, y)‖ ^ 2) volume := by
    by_cases ht : t ∈ bad
    · simp [f, ht]
    · have ht₀ : t ∉ bad₀ := fun h => ht (hbad₀subset h)
      have hgood : Integrable (fun y => ‖f₀ (t, y)‖ ^ 2) volume ∧
          Integrable (fun y => ‖g₀ (t, y)‖ ^ 2) volume := by
        simpa [bad₀] using ht₀
      simpa only [f, ite_eq_right ht] using hgood.1
  have hgSqSection (t : ℝ) : Integrable (fun y => ‖g (t, y)‖ ^ 2) volume := by
    by_cases ht : t ∈ bad
    · simp [g, ht]
    · have ht₀ : t ∉ bad₀ := fun h => ht (hbad₀subset h)
      have hgood : Integrable (fun y => ‖f₀ (t, y)‖ ^ 2) volume ∧
          Integrable (fun y => ‖g₀ (t, y)‖ ^ 2) volume := by
        simpa [bad₀] using ht₀
      simpa only [g, ite_eq_right ht] using hgood.2
  have hfSectionMeas (t : ℝ) : Measurable (fun y => f (t, y)) := by
    exact hfmeas.comp (by fun_prop)
  have hgSectionMeas (t : ℝ) : Measurable (fun y => g (t, y)) := by
    exact hgmeas.comp (by fun_prop)
  have hfSectionLp (t : ℝ) : MemLp (fun y => f (t, y)) 2 volume := by
    exact (memLp_two_iff_integrable_sq_norm (hfSectionMeas t).aestronglyMeasurable).2
      (hfSqSection t)
  have hgSectionLp (t : ℝ) : MemLp (fun y => g (t, y)) 2 volume := by
    exact (memLp_two_iff_integrable_sq_norm (hgSectionMeas t).aestronglyMeasurable).2
      (hgSqSection t)
  have hfSectionSupport (t : ℝ) : Function.support (fun y => f (t, y)) ⊆ P := by
    intro y hy
    have hy' : f (t, y) ≠ 0 := by simpa using hy
    exact (hfsupport hy').2
  have hgSectionSupport (t : ℝ) : Function.support (fun y => g (t, y)) ⊆ P := by
    intro y hy
    have hy' : g (t, y) ≠ 0 := by simpa using hy
    exact (hgsupport hy').2
  have hPfinite : volume P ≠ (⊤ : ℝ≥0∞) := hP.measure_ne_top
  have hfSectionOne (t : ℝ) : MemLp (fun y => f (t, y)) 1 volume :=
    (hfSectionLp t).mono_exponent_of_measure_support_ne_top
      (fun y hy => by
        by_contra hne
        exact hy (hfSectionSupport t (Function.mem_support.mpr hne))) hPfinite (by norm_num)
  have hgSectionOne (t : ℝ) : MemLp (fun y => g (t, y)) 1 volume :=
    (hgSectionLp t).mono_exponent_of_measure_support_ne_top
      (fun y hy => by
        by_contra hne
        exact hy (hgSectionSupport t (Function.mem_support.mpr hne))) hPfinite (by norm_num)
  have hfSectionInt (t : ℝ) : Integrable (fun y => f (t, y)) volume :=
    memLp_one_iff_integrable.mp (hfSectionOne t)
  have hgSectionInt (t : ℝ) : Integrable (fun y => g (t, y)) volume :=
    memLp_one_iff_integrable.mp (hgSectionOne t)
  have hfgEq : ∀ᵐ z ∂μ, f z = u z ∧ g z = s z := by
    filter_upwards [hfeq, hgeq] with z hf hg
    exact ⟨hf, hg⟩
  have hfgEqProd : ∀ᵐ z ∂((volume.restrict T).prod (volume.restrict P)),
      f z = u z ∧ g z = s z := by
    rw [Measure.prod_restrict]
    exact hfgEq
  have hfgSlices := Measure.ae_ae_of_ae_prod hfgEqProd
  have hfgSlices' : ∀ᵐ t ∂(volume.restrict T), ∀ᵐ y ∂(volume.restrict P),
      f (t, y) = u (t, y) ∧ g (t, y) = s (t, y) := by
    simpa using hfgSlices
  let Ef : ℝ → ℝ := fun t => ∫ y, ‖f (t, y)‖ ^ 2 ∂volume
  let Eg : ℝ → ℝ := fun t => ∫ y, ‖g (t, y)‖ ^ 2 ∂volume
  have hEfInt : Integrable Ef volume := by
    simpa [Ef] using hfSqFull.integral_prod_left
  have hEgInt : Integrable Eg volume := by
    simpa [Eg] using hgSqFull.integral_prod_left
  have hEfNonneg (t : ℝ) : 0 ≤ Ef t := by
    apply integral_nonneg
    intro y
    positivity
  have hEgNonneg (t : ℝ) : 0 ≤ Eg t := by
    apply integral_nonneg
    intro y
    positivity
  have hEfMeas : Measurable Ef := by
    have hnormStrong : StronglyMeasurable (fun z : ℝ × Phase d => ‖f z‖) :=
      hfmeas.stronglyMeasurable.norm
    have hstrong : StronglyMeasurable (fun z : ℝ × Phase d => ‖f z‖ ^ 2) := by
      have hsq : (fun z : ℝ × Phase d => ‖f z‖ ^ 2) =
          (fun z => ‖f z‖ * ‖f z‖) := by
        funext z
        simp [pow_two]
      rw [hsq]
      exact hnormStrong.mul hnormStrong
    exact hstrong.integral_prod_right'.measurable
  have hEgMeas : Measurable Eg := by
    have hnormStrong : StronglyMeasurable (fun z : ℝ × Phase d => ‖g z‖) :=
      hgmeas.stronglyMeasurable.norm
    have hstrong : StronglyMeasurable (fun z : ℝ × Phase d => ‖g z‖ ^ 2) := by
      have hsq : (fun z : ℝ × Phase d => ‖g z‖ ^ 2) =
          (fun z => ‖g z‖ * ‖g z‖) := by
        funext z
        simp [pow_two]
      rw [hsq]
      exact hnormStrong.mul hnormStrong
    exact hstrong.integral_prod_right'.measurable
  let oneP : Phase d → ℝ := P.indicator fun _ => (1 : ℝ)
  have honePLp : MemLp oneP 2 volume :=
    memLp_indicator_const 2 hP.measurableSet.nullMeasurableSet 1 (Or.inr hP.measure_ne_top)
  have honePIntegral : (∫ y, oneP y ^ 2 ∂volume) = (volume P).toReal := by
    calc
      (∫ y, oneP y ^ 2 ∂volume) =
          ∫ y, P.indicator (fun _ : Phase d => (1 : ℝ)) y ∂volume := by
            apply integral_congr_ae
            filter_upwards with y
            by_cases hy : y ∈ P <;> simp [oneP, hy]
      _ = (volume P).toReal := by
            rw [integral_indicator hP.measurableSet]
            simp [Measure.real_def]
  have hFIntegral (t : ℝ) : (∫ y, f (t, y) ^ 2 ∂volume) = Ef t := by
    simp [Ef, Real.norm_eq_abs]
  have hGIntegral (t : ℝ) : (∫ y, g (t, y) ^ 2 ∂volume) = Eg t := by
    simp [Eg, Real.norm_eq_abs]
  have hFBound (t : ℝ) :
      (∫ y, ‖f (t, y)‖ ∂volume) ≤ Real.sqrt ((volume P).toReal) * Real.sqrt (Ef t) := by
    have hprodLp : MemLp (fun y => f (t, y)) (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using hfSectionLp t
    have honePLp' : MemLp oneP (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using honePLp
    have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hprodLp honePLp'
    have hHolder' :
        (∫ y, ‖f (t, y)‖ * ‖oneP y‖ ∂volume) ≤
          Real.sqrt (Ef t) * Real.sqrt ((volume P).toReal) := by
      calc
        (∫ y, ‖f (t, y)‖ * ‖oneP y‖ ∂volume) =
            ∫ y, |f (t, y)| * |oneP y| ∂volume := by simp [Real.norm_eq_abs]
        _ ≤ (∫ y, f (t, y) ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
            (∫ y, oneP y ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by simpa using hHolder
        _ = Real.sqrt (Ef t) * Real.sqrt ((volume P).toReal) := by
            rw [hFIntegral, honePIntegral, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hIntEq :
        (∫ y, ‖f (t, y)‖ ∂volume) =
          ∫ y, ‖f (t, y)‖ * ‖oneP y‖ ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ P
      · simp [oneP, hy]
      · have hy0 : f (t, y) = 0 := by
          by_contra hne
          exact hy (hfSectionSupport t (Function.mem_support.mpr hne))
        simp [oneP, hy, hy0]
    rw [hIntEq]
    calc
      _ ≤ Real.sqrt (Ef t) * Real.sqrt ((volume P).toReal) := hHolder'
      _ = Real.sqrt ((volume P).toReal) * Real.sqrt (Ef t) := mul_comm _ _
  have hGBound (t : ℝ) :
      (∫ y, ‖g (t, y)‖ ∂volume) ≤ Real.sqrt ((volume P).toReal) * Real.sqrt (Eg t) := by
    have hprodLp : MemLp (fun y => g (t, y)) (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using hgSectionLp t
    have honePLp' : MemLp oneP (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using honePLp
    have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hprodLp honePLp'
    have hHolder' :
        (∫ y, ‖g (t, y)‖ * ‖oneP y‖ ∂volume) ≤
          Real.sqrt (Eg t) * Real.sqrt ((volume P).toReal) := by
      calc
        (∫ y, ‖g (t, y)‖ * ‖oneP y‖ ∂volume) =
            ∫ y, |g (t, y)| * |oneP y| ∂volume := by simp [Real.norm_eq_abs]
        _ ≤ (∫ y, g (t, y) ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
            (∫ y, oneP y ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by simpa using hHolder
        _ = Real.sqrt (Eg t) * Real.sqrt ((volume P).toReal) := by
            rw [hGIntegral, honePIntegral, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hIntEq :
        (∫ y, ‖g (t, y)‖ ∂volume) =
          ∫ y, ‖g (t, y)‖ * ‖oneP y‖ ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ P
      · simp [oneP, hy]
      · have hy0 : g (t, y) = 0 := by
          by_contra hne
          exact hy (hgSectionSupport t (Function.mem_support.mpr hne))
        simp [oneP, hy, hy0]
    rw [hIntEq]
    calc
      _ ≤ Real.sqrt (Eg t) * Real.sqrt ((volume P).toReal) := hHolder'
      _ = Real.sqrt ((volume P).toReal) * Real.sqrt (Eg t) := mul_comm _ _
  let c : ℝ := Real.sqrt ((volume P).toReal)
  let M : ℝ → ℝ := fun t => c * (Real.sqrt (Ef t) + Real.sqrt (Eg t))
  have hEfRootSq : Integrable (fun t => ‖Real.sqrt (Ef t)‖ ^ 2) volume := by
    have hEq : (fun t => ‖Real.sqrt (Ef t)‖ ^ 2) = Ef := by
      funext t
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (Ef t)), Real.sq_sqrt (hEfNonneg t)]
    exact hEfInt.congr (Filter.Eventually.of_forall fun t => (congrFun hEq t).symm)
  have hEgRootSq : Integrable (fun t => ‖Real.sqrt (Eg t)‖ ^ 2) volume := by
    have hEq : (fun t => ‖Real.sqrt (Eg t)‖ ^ 2) = Eg := by
      funext t
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (Eg t)), Real.sq_sqrt (hEgNonneg t)]
    exact hEgInt.congr (Filter.Eventually.of_forall fun t => (congrFun hEq t).symm)
  have hEfRootMeas : Measurable (fun t => Real.sqrt (Ef t)) :=
    Real.continuous_sqrt.measurable.comp hEfMeas
  have hEgRootMeas : Measurable (fun t => Real.sqrt (Eg t)) :=
    Real.continuous_sqrt.measurable.comp hEgMeas
  have hEfRootLp : MemLp (fun t => Real.sqrt (Ef t)) 2 volume := by
    exact (memLp_two_iff_integrable_sq_norm hEfRootMeas.aestronglyMeasurable).2 hEfRootSq
  have hEgRootLp : MemLp (fun t => Real.sqrt (Eg t)) 2 volume := by
    exact (memLp_two_iff_integrable_sq_norm hEgRootMeas.aestronglyMeasurable).2 hEgRootSq
  have hMLp : MemLp M 2 volume := by
    simpa [M, c] using (hEfRootLp.add hEgRootLp).const_mul c
  have hMmeas : Measurable M := by
    exact (hEfRootMeas.add hEgRootMeas).const_mul c
  have hMnonneg (t : ℝ) : 0 ≤ M t := by
    positivity [hEfNonneg t, hEgNonneg t]
  have hEfZero (t : ℝ) (ht : t ∉ T) : Ef t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with y
    have hy0 : f (t, y) = 0 := by
      by_contra hne
      exact ht (hfsupport (Function.mem_support.mpr hne)).1
    simp [hy0]
  have hEgZero (t : ℝ) (ht : t ∉ T) : Eg t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with y
    have hy0 : g (t, y) = 0 := by
      by_contra hne
      exact ht (hgsupport (Function.mem_support.mpr hne)).1
    simp [hy0]
  have hMone : MemLp M 1 volume :=
    hMLp.mono_exponent_of_measure_support_ne_top
      (fun t ht => by simp [M, c, hEfZero t ht, hEgZero t ht])
      hT.measure_ne_top (by norm_num)
  have hMint : Integrable M volume := memLp_one_iff_integrable.mp hMone
  refine ⟨f, g, hfmeas, hgmeas, ?_, ?_, hfgSlices', ?_, ?_⟩
  · simpa [S] using hfsupport
  · simpa [S] using hgsupport
  · intro t
    exact ⟨hfSectionInt t, hgSectionInt t⟩
  · refine ⟨M, hMmeas, hMnonneg, hMint, hMLp, ?_⟩
    intro t
    calc
      (∫ y, ‖f (t, y)‖ ∂volume) + (∫ y, ‖g (t, y)‖ ∂volume) ≤
          c * Real.sqrt (Ef t) + c * Real.sqrt (Eg t) :=
        add_le_add (hFBound t) (hGBound t)
      _ = M t := by simp [M, c]; ring

end GKEK.Internal.Cauchy
