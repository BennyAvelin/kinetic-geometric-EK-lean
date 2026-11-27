/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Smooth positive-part regularizer
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval ContDiff

namespace GKEK.Internal.Cauchy

private def regProfile (h : ℝ → ℝ) (a : {a : ℝ // 0 < a}) : ℝ → ℝ :=
  fun x => h (x / a.1)

private theorem regProfile_continuous (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (a : {a : ℝ // 0 < a}) : Continuous (regProfile h a) := by
  exact hh.continuous.comp (continuous_id.div_const a.1)

private theorem regRegularizer_decomp (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (a : {a : ℝ // 0 < a}) (r : ℝ) :
    positivePartRegularizer h a r =
      r * (∫ s in (0 : ℝ)..r, regProfile h a s) -
        ∫ s in (0 : ℝ)..r, s * regProfile h a s := by
  let f := regProfile h a
  have hf : Continuous f := regProfile_continuous h hh a
  have hsf : Continuous (fun s : ℝ => s * f s) := continuous_id.mul hf
  have hfi : IntervalIntegrable f volume 0 r := hf.intervalIntegrable _ _
  have hsfi : IntervalIntegrable (fun s : ℝ => s * f s) volume 0 r :=
    hsf.intervalIntegrable _ _
  rw [positivePartRegularizer]
  calc
    (∫ s in (0 : ℝ)..r, (r - s) * f s) =
        ∫ s in (0 : ℝ)..r, (r * f s - s * f s) := by
          apply intervalIntegral.integral_congr
          intro s hs
          ring
    _ = (∫ s in (0 : ℝ)..r, r * f s) -
        ∫ s in (0 : ℝ)..r, s * f s := by
          exact intervalIntegral.integral_sub (hfi.const_mul r) hsfi
    _ = r * (∫ s in (0 : ℝ)..r, f s) -
        ∫ s in (0 : ℝ)..r, s * f s := by simp

private theorem regRegularizer_hasDerivAt (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (a : {a : ℝ // 0 < a}) (r : ℝ) :
    HasDerivAt (positivePartRegularizer h a)
      (∫ s in (0 : ℝ)..r, regProfile h a s) r := by
  let f := regProfile h a
  let A : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, f s
  let B : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, s * f s
  have hf : Continuous f := regProfile_continuous h hh a
  have hsf : Continuous (fun s : ℝ => s * f s) := continuous_id.mul hf
  have hA : HasDerivAt A (f r) r := hf.integral_hasStrictDerivAt 0 r |>.hasDerivAt
  have hB : HasDerivAt B (r * f r) r := hsf.integral_hasStrictDerivAt 0 r |>.hasDerivAt
  have hprod : HasDerivAt (fun x => x * A x) (A r + r * f r) r := by
    have hprod₀ := (hasDerivAt_id r).mul hA
    have hmap : id * A = (fun x => x * A x) := by
      funext x
      rfl
    rw [hmap] at hprod₀
    simpa only [id_def, one_mul] using hprod₀
  have hsub : HasDerivAt (fun x => x * A x - B x) (A r) r := by
    convert hprod.sub hB using 1
    ring
  have hfun : positivePartRegularizer h a = (fun x => x * A x - B x) := by
    funext x
    exact regRegularizer_decomp h hh a x
  rw [hfun]
  exact hsub

private theorem regRegularizer_deriv (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (a : {a : ℝ // 0 < a}) :
    deriv (positivePartRegularizer h a) =
      fun r => ∫ s in (0 : ℝ)..r, regProfile h a s := by
  funext r
  exact (regRegularizer_hasDerivAt h hh a r).deriv

private theorem regRegularizer_second_deriv (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (a : {a : ℝ // 0 < a}) :
    deriv (deriv (positivePartRegularizer h a)) = fun r => h (r / a.1) := by
  funext r
  rw [regRegularizer_deriv h hh a]
  exact Continuous.deriv_integral (regProfile h a) (regProfile_continuous h hh a) 0 r

private theorem regProfile_value_bounds (h : ℝ → ℝ) (hmono : Monotone h)
    (hzero : ∀ r : ℝ, r ≤ 0 → h r = 0) (hone : ∀ r, 1 ≤ r → h r = 1)
    (x : ℝ) : 0 ≤ h x ∧ h x ≤ 1 := by
  by_cases hx : x ≤ 0
  · rw [hzero x hx]
    norm_num
  · have hx0 : 0 ≤ x := le_of_not_ge hx
    have hxone : h x ≤ 1 := by
      by_cases hx1 : x ≤ 1
      · have hle := hmono hx1
        simpa [hzero 0 le_rfl, hone 1 le_rfl] using hle
      · rw [hone x (le_of_not_ge hx1)]
    have hxnonneg : 0 ≤ h x := by
      have hle := hmono hx0
      simpa [hzero 0 le_rfl] using hle
    exact ⟨hxnonneg, hxone⟩

private theorem regProfile_bounds (h : ℝ → ℝ) (hmono : Monotone h)
    (hzero : ∀ r : ℝ, r ≤ 0 → h r = 0) (hone : ∀ r, 1 ≤ r → h r = 1)
    (a : {a : ℝ // 0 < a}) (x : ℝ) :
    0 ≤ regProfile h a x ∧ regProfile h a x ≤ 1 :=
  regProfile_value_bounds h hmono hzero hone (x / a.1)

private theorem regProfile_eq_zero_of_nonpos (h : ℝ → ℝ)
    (hzero : ∀ r : ℝ, r ≤ 0 → h r = 0) (a : {a : ℝ // 0 < a})
    {r s : ℝ} (hr : r ≤ 0) (hs : s ∈ uIcc 0 r) : regProfile h a s = 0 := by
  have hs' : s ∈ Icc r 0 := by simpa [uIcc_of_ge hr] using hs
  unfold regProfile
  rw [hzero]
  exact div_nonpos_of_nonpos_of_nonneg hs'.2 a.property.le

private theorem regProfile_eq_one_of_scale_le (h : ℝ → ℝ)
    (hone : ∀ r, 1 ≤ r → h r = 1) (a : {a : ℝ // 0 < a})
    {x : ℝ} (ha : a.1 ≤ x) : regProfile h a x = 1 := by
  unfold regProfile
  apply hone
  apply (le_div_iff₀ a.property).2
  nlinarith

private theorem regProfile_integral_error (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hmono : Monotone h) (hzero : ∀ r : ℝ, r ≤ 0 → h r = 0)
    (hone : ∀ r, 1 ≤ r → h r = 1) {r : ℝ}
    (a : {a : ℝ // 0 < a}) (har : a.1 < r) :
    |(∫ s in (0 : ℝ)..r, regProfile h a s) - r| ≤ a.1 := by
  let f := regProfile h a
  have hf : Continuous f := regProfile_continuous h hh a
  have hfi : IntervalIntegrable f volume 0 r := hf.intervalIntegrable _ _
  have hfa : IntervalIntegrable f volume 0 a.1 := hf.intervalIntegrable _ _
  have hfar : IntervalIntegrable f volume a.1 r := hf.intervalIntegrable _ _
  have htail : ∫ s in a.1..r, f s = ∫ s in a.1..r, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc a.1 r := by simpa [uIcc_of_le har.le] using hs
    exact regProfile_eq_one_of_scale_le h hone a hs'.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hfa hfar
  have hAsplit : (∫ s in (0 : ℝ)..r, f s) =
      (∫ s in (0 : ℝ)..a.1, f s) + (r - a.1) := by
    calc
      (∫ s in (0 : ℝ)..r, f s) =
          (∫ s in (0 : ℝ)..a.1, f s) + ∫ s in a.1..r, f s := hsplit.symm
      _ = (∫ s in (0 : ℝ)..a.1, f s) + (r - a.1) := by rw [htail]; simp
  have hA_nonneg : 0 ≤ ∫ s in (0 : ℝ)..a.1, f s := by
    apply intervalIntegral.integral_nonneg a.property.le
    intro s hs
    exact (regProfile_bounds h hmono hzero hone a s).1
  have hA_le : (∫ s in (0 : ℝ)..a.1, f s) ≤ a.1 := by
    have hmonoI := intervalIntegral.integral_mono_on a.property.le hfa
      (continuous_const.intervalIntegrable 0 a.1)
      (fun s hs => (regProfile_bounds h hmono hzero hone a s).2)
    simpa using hmonoI
  rw [hAsplit]
  rw [abs_le]
  constructor <;> linarith

private theorem regKernel_integral (r : ℝ) :
    (∫ s in (0 : ℝ)..r, (r - s)) = r ^ 2 / 2 := by
  calc
    (∫ s in (0 : ℝ)..r, (r - s)) =
        ∫ s in (0 : ℝ)..r, ((fun _ : ℝ => r) s - id s) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rfl
    _ = (∫ s in (0 : ℝ)..r, (fun _ : ℝ => r) s) -
        ∫ s in (0 : ℝ)..r, id s :=
          intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 r)
            (continuous_id.intervalIntegrable 0 r)
    _ = r ^ 2 / 2 := by
      simp [integral_id]
      ring

private theorem regRegularizer_value_error (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hmono : Monotone h) (hzero : ∀ r : ℝ, r ≤ 0 → h r = 0)
    (hone : ∀ r, 1 ≤ r → h r = 1) {r : ℝ}
    (a : {a : ℝ // 0 < a}) (har : a.1 < r) :
    |positivePartRegularizer h a r - r ^ 2 / 2| ≤ a.1 * r := by
  let f := regProfile h a
  let g : ℝ → ℝ := fun s => (r - s) * f s
  let q : ℝ → ℝ := fun s => r - s
  have hf : Continuous f := regProfile_continuous h hh a
  have hg : Continuous g := (continuous_const.sub continuous_id).mul hf
  have hq : Continuous q := continuous_const.sub continuous_id
  have hgi0 : IntervalIntegrable g volume 0 a.1 := hg.intervalIntegrable _ _
  have hgi1 : IntervalIntegrable g volume a.1 r := hg.intervalIntegrable _ _
  have hqi0 : IntervalIntegrable q volume 0 a.1 := hq.intervalIntegrable _ _
  have hqi1 : IntervalIntegrable q volume a.1 r := hq.intervalIntegrable _ _
  have htail : (∫ s in a.1..r, g s) = ∫ s in a.1..r, q s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc a.1 r := by simpa [uIcc_of_le har.le] using hs
    change (r - s) * regProfile h a s = r - s
    rw [regProfile_eq_one_of_scale_le h hone a hs'.1]
    ring
  have hBetaSplit : positivePartRegularizer h a r =
      (∫ s in (0 : ℝ)..a.1, g s) + (∫ s in a.1..r, q s) := by
    rw [positivePartRegularizer]
    calc
      (∫ s in (0 : ℝ)..r, (r - s) * f s) =
          (∫ s in (0 : ℝ)..a.1, g s) + (∫ s in a.1..r, g s) :=
            (intervalIntegral.integral_add_adjacent_intervals hgi0 hgi1).symm
      _ = (∫ s in (0 : ℝ)..a.1, g s) + (∫ s in a.1..r, q s) := by rw [htail]
  have hRefSplit : r ^ 2 / 2 =
      (∫ s in (0 : ℝ)..a.1, q s) + (∫ s in a.1..r, q s) := by
    calc
      r ^ 2 / 2 = ∫ s in (0 : ℝ)..r, q s := (regKernel_integral r).symm
      _ = (∫ s in (0 : ℝ)..a.1, q s) + (∫ s in a.1..r, q s) :=
          (intervalIntegral.integral_add_adjacent_intervals hqi0 hqi1).symm
  have hB_nonneg : 0 ≤ ∫ s in (0 : ℝ)..a.1, g s := by
    apply intervalIntegral.integral_nonneg a.property.le
    intro s hs
    have hs' : s ∈ Icc 0 a.1 := hs
    have hrf : 0 ≤ r - s := by linarith [hs'.2, har]
    exact mul_nonneg hrf (regProfile_bounds h hmono hzero hone a s).1
  have hB_le_C : (∫ s in (0 : ℝ)..a.1, g s) ≤ ∫ s in (0 : ℝ)..a.1, q s := by
    apply intervalIntegral.integral_mono_on a.property.le hgi0 hqi0
    intro s hs
    have hs' : s ∈ Icc 0 a.1 := hs
    have hrf : 0 ≤ r - s := by linarith [har, hs'.2, a.property]
    change (r - s) * regProfile h a s ≤ r - s
    calc
      (r - s) * regProfile h a s ≤ (r - s) * 1 :=
        mul_le_mul_of_nonneg_left (regProfile_bounds h hmono hzero hone a s).2 hrf
      _ = r - s := by ring
  have hC_le : (∫ s in (0 : ℝ)..a.1, q s) ≤ a.1 * r := by
    have hmonoI := intervalIntegral.integral_mono_on a.property.le hqi0
      (continuous_const.intervalIntegrable 0 a.1)
      (fun s hs => by
        have hs' : s ∈ Icc 0 a.1 := hs
        change r - s ≤ r
        linarith [hs'.1])
    simpa [mul_comm] using hmonoI
  have hdiff : positivePartRegularizer h a r - r ^ 2 / 2 =
      (∫ s in (0 : ℝ)..a.1, g s) - (∫ s in (0 : ℝ)..a.1, q s) := by
    rw [hBetaSplit, hRefSplit]
    ring
  rw [hdiff, abs_of_nonpos (by linarith)]
  linarith

/-- Smooth convex positive-part approximants (the positive part regularizer step in the proof of
Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem positivePartRegularizerProperties (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hmono : Monotone h) (hzero : ∀ r : ℝ, r ≤ 0 → h r = 0)
    (hone : ∀ r, 1 ≤ r → h r = 1) (a : {a : ℝ // 0 < a}) :
    ContDiff ℝ 2 (positivePartRegularizer h a) ∧
      (deriv (deriv (positivePartRegularizer h a)) = fun r => h (r / a.1)) ∧
      positivePartRegularizer h a 0 = 0 ∧ deriv (positivePartRegularizer h a) 0 = 0 ∧
      (∀ r : ℝ, 0 ≤ deriv (positivePartRegularizer h a) r ∧
        deriv (positivePartRegularizer h a) r ≤ max r 0) ∧
      (∀ r : ℝ, 0 ≤ deriv (deriv (positivePartRegularizer h a)) r ∧
        deriv (deriv (positivePartRegularizer h a)) r ≤ 1) ∧
      (∀ r : ℝ, ∀ η : ℝ, 0 < η → ∃ a₀ : ℝ, 0 < a₀ ∧
        ∀ a₁ : {r : ℝ // 0 < r}, a₁.1 < a₀ →
          |positivePartRegularizer h a₁ r - (max r 0) ^ 2 / 2| < η) ∧
      (∀ r : ℝ, ∀ η : ℝ, 0 < η → ∃ a₀ : ℝ, 0 < a₀ ∧
        ∀ a₁ : {r : ℝ // 0 < r}, a₁.1 < a₀ →
          |deriv (positivePartRegularizer h a₁) r - max r 0| < η) ∧
      (∀ r : ℝ, ∀ η : ℝ, 0 < η → ∃ a₀ : ℝ, 0 < a₀ ∧
        ∀ a₁ : {r : ℝ // 0 < r}, a₁.1 < a₀ →
          |deriv (deriv (positivePartRegularizer h a₁)) r -
            (if 0 < r then 1 else 0)| < η) := by
  let f := regProfile h a
  let A : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, f s
  have hf : Continuous f := regProfile_continuous h hh a
  have hfc : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x => h (x / a.1))
    fun_prop
  have hAderiv : deriv A = f := by
    funext r
    exact Continuous.deriv_integral f hf 0 r
  have hAdiff : Differentiable ℝ A := fun r =>
    ((hf.integral_hasStrictDerivAt 0 r).hasDerivAt).differentiableAt
  have hAC1 : ContDiff ℝ 1 A := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hAdiff, by rw [hAderiv]; exact hfc.continuous⟩
  have hβdiff : Differentiable ℝ (positivePartRegularizer h a) := by
    intro r
    exact (regRegularizer_hasDerivAt h hh a r).differentiableAt
  have hβderivC1 : ContDiff ℝ 1 (deriv (positivePartRegularizer h a)) := by
    rw [regRegularizer_deriv h hh a]
    simpa [A, f] using hAC1
  have hβC2 : ContDiff ℝ 2 (positivePartRegularizer h a) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hβdiff, by simp, hβderivC1⟩
  have hsecond := regRegularizer_second_deriv h hh a
  have hderivBounds : ∀ r : ℝ,
      0 ≤ deriv (positivePartRegularizer h a) r ∧
        deriv (positivePartRegularizer h a) r ≤ max r 0 := by
    intro r
    rw [regRegularizer_deriv h hh a]
    change 0 ≤ (∫ s in (0 : ℝ)..r, regProfile h a s) ∧
      (∫ s in (0 : ℝ)..r, regProfile h a s) ≤ max r 0
    by_cases hr : r ≤ 0
    · have hzeroI : (∫ s in (0 : ℝ)..r, regProfile h a s) = 0 := by
        calc
          (∫ s in (0 : ℝ)..r, regProfile h a s) =
              ∫ s in (0 : ℝ)..r, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            exact regProfile_eq_zero_of_nonpos h hzero a hr hs
          _ = 0 := by simp
      rw [hzeroI]
      simp [hr]
    · have hr0 : 0 ≤ r := le_of_not_ge hr
      have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hr0
        (fun s hs => (regProfile_bounds h hmono hzero hone a s).1)
      have hupper := intervalIntegral.integral_mono_on (μ := volume) hr0
        (hf.intervalIntegrable 0 r) (continuous_const.intervalIntegrable 0 r)
        (fun s hs => (regProfile_bounds h hmono hzero hone a s).2)
      constructor
      · exact hnonneg
      · simpa [max_eq_left hr0] using hupper
  have hsecondBounds : ∀ r : ℝ,
      0 ≤ deriv (deriv (positivePartRegularizer h a)) r ∧
        deriv (deriv (positivePartRegularizer h a)) r ≤ 1 := by
    intro r
    rw [hsecond]
    simpa [regProfile] using regProfile_bounds h hmono hzero hone a r
  have hbeta0 : positivePartRegularizer h a 0 = 0 := by
    simp [positivePartRegularizer]
  have hderiv0 : deriv (positivePartRegularizer h a) 0 = 0 := by
    rw [regRegularizer_deriv h hh a]
    simp
  have hvalueLimit : ∀ r : ℝ, ∀ η : ℝ, 0 < η →
      ∃ a₀ : ℝ, 0 < a₀ ∧
        ∀ a₁ : {r : ℝ // 0 < r}, a₁.1 < a₀ →
          |positivePartRegularizer h a₁ r - (max r 0) ^ 2 / 2| < η := by
    intro r η hη
    by_cases hr : 0 < r
    · refine ⟨min r (η / r), lt_min hr (div_pos hη hr), ?_⟩
      intro a₁ ha₁
      have har : a₁.1 < r := lt_of_lt_of_le ha₁ (min_le_left _ _)
      have heta : a₁.1 < η / r := lt_of_lt_of_le ha₁ (min_le_right _ _)
      have herr := regRegularizer_value_error h hh hmono hzero hone a₁ har
      have hmul : a₁.1 * r < η := (lt_div_iff₀ hr).1 heta
      calc
        |positivePartRegularizer h a₁ r - (max r 0) ^ 2 / 2| =
            |positivePartRegularizer h a₁ r - r ^ 2 / 2| := by
              rw [max_eq_left hr.le]
        _ ≤ a₁.1 * r := herr
        _ < η := hmul
    · have hr0 : r ≤ 0 := le_of_not_gt hr
      refine ⟨η, hη, ?_⟩
      intro a₁ ha₁
      have hzeroβ : positivePartRegularizer h a₁ r = 0 := by
        rw [positivePartRegularizer]
        calc
          (∫ s in (0 : ℝ)..r, (r - s) * h (s / a₁.1)) =
              ∫ s in (0 : ℝ)..r, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            have hprof := regProfile_eq_zero_of_nonpos h hzero a₁ hr0 hs
            change h (s / a₁.1) = 0 at hprof
            change (r - s) * h (s / a₁.1) = 0
            rw [hprof]
            ring
          _ = 0 := by simp
      simpa [hzeroβ, max_eq_right hr0] using hη
  have hderivLimit : ∀ r : ℝ, ∀ η : ℝ, 0 < η →
      ∃ a₀ : ℝ, 0 < a₀ ∧
        ∀ a₁ : {r : ℝ // 0 < r}, a₁.1 < a₀ →
          |deriv (positivePartRegularizer h a₁) r - max r 0| < η := by
    intro r η hη
    by_cases hr : 0 < r
    · refine ⟨min r η, lt_min hr hη, ?_⟩
      intro a₁ ha₁
      have har : a₁.1 < r := lt_of_lt_of_le ha₁ (min_le_left _ _)
      have heta : a₁.1 < η := lt_of_lt_of_le ha₁ (min_le_right _ _)
      have herr := regProfile_integral_error h hh hmono hzero hone a₁ har
      have hbound : |(∫ s in (0 : ℝ)..r, regProfile h a₁ s) - r| < η :=
        lt_of_le_of_lt herr heta
      simpa [regRegularizer_deriv h hh a₁, max_eq_left hr.le] using hbound
    · have hr0 : r ≤ 0 := le_of_not_gt hr
      refine ⟨η, hη, ?_⟩
      intro a₁ ha₁
      have hzeroD : deriv (positivePartRegularizer h a₁) r = 0 := by
        rw [regRegularizer_deriv h hh a₁]
        calc
          (∫ s in (0 : ℝ)..r, regProfile h a₁ s) =
              ∫ s in (0 : ℝ)..r, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            exact regProfile_eq_zero_of_nonpos h hzero a₁ hr0 hs
          _ = 0 := by simp
      simpa [hzeroD, max_eq_right hr0] using hη
  have hsecondLimit : ∀ r : ℝ, ∀ η : ℝ, 0 < η →
      ∃ a₀ : ℝ, 0 < a₀ ∧
        ∀ a₁ : {r : ℝ // 0 < r}, a₁.1 < a₀ →
          |deriv (deriv (positivePartRegularizer h a₁)) r -
            (if 0 < r then 1 else 0)| < η := by
    intro r η hη
    by_cases hr : 0 < r
    · refine ⟨r, hr, ?_⟩
      intro a₁ ha₁
      have hval' : regProfile h a₁ r = 1 :=
        regProfile_eq_one_of_scale_le h hone a₁ (le_of_lt ha₁)
      have hval : h (r / a₁.1) = 1 := by simpa [regProfile] using hval'
      rw [regRegularizer_second_deriv h hh a₁]
      change |h (r / a₁.1) - (if 0 < r then 1 else 0)| < η
      rw [hval]
      simpa [hr] using hη
    · refine ⟨η, hη, ?_⟩
      intro a₁ ha₁
      have hr0 : r ≤ 0 := le_of_not_gt hr
      have harg : r / a₁.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr0 a₁.property.le
      rw [regRegularizer_second_deriv h hh a₁]
      simpa [hzero, harg, hr] using hη
  refine ⟨hβC2, ?_, hbeta0, hderiv0, hderivBounds, hsecondBounds,
    hvalueLimit, hderivLimit, hsecondLimit⟩
  exact hsecond

end GKEK.Internal.Cauchy
