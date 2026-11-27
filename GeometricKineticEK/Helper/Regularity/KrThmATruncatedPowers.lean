/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenorm
public import GeometricKineticEK.Helper.Regularity.KrSecSettingFluxOperations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Truncated power renormalizations

The truncated powers step in the proof of the local upper bound for kinetic subsolutions. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace GKEK.Internal.Regularity

private def truncatedPowerFloor (a x : ℝ) : ℝ :=
  a / 2 + Real.smoothTransition ((x - a / 4) / (a / 4)) * (x - a / 2)

private def truncatedPowerLowerCutoff (a x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a / 2) / (a / 4))

private def truncatedPowerUpperCutoff (M x : ℝ) : ℝ :=
  1 - Real.smoothTransition (x / M - 1)

private def truncatedPowerCurvature (a p M x : ℝ) : ℝ :=
  p * (p - 1) * Real.rpow (truncatedPowerFloor a x) (p - 2) *
    truncatedPowerLowerCutoff a x * truncatedPowerUpperCutoff M x

private def truncatedPowerReferenceSlope (p x : ℝ) : ℝ :=
  p * x ^ (p - 1)

private def truncatedPowerReferenceCurvature (p x : ℝ) : ℝ :=
  p * (p - 1) * x ^ (p - 2)

private def truncatedPowerSlope (a p M x : ℝ) : ℝ :=
  p * Real.rpow a (p - 1) + ∫ t in a..x, truncatedPowerCurvature a p M t

private def truncatedPowerBeta (a p M x : ℝ) : ℝ :=
  Real.rpow a p + ∫ t in a..x, truncatedPowerSlope a p M t

private theorem truncatedPowerFloor_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (truncatedPowerFloor a) := by
  change ContDiff ℝ ∞ (fun x : ℝ =>
    a / 2 + Real.smoothTransition ((x - a / 4) / (a / 4)) * (x - a / 2))
  fun_prop

private theorem truncatedPowerFloor_eq_of_half_le {a x : ℝ} (ha : 0 < a)
    (hx : a / 2 ≤ x) : truncatedPowerFloor a x = x := by
  rw [truncatedPowerFloor]
  have harg : 1 ≤ (x - a / 4) / (a / 4) := by
    rw [one_le_div (by positivity : 0 < a / 4)]
    linarith
  rw [Real.smoothTransition.one_of_one_le harg]
  ring_nf

private theorem truncatedPowerFloor_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < truncatedPowerFloor a x := by
  by_cases hx : x ≤ a / 4
  · have harg : (x - a / 4) / (a / 4) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [truncatedPowerFloor, Real.smoothTransition.zero_of_nonpos harg]
    nlinarith [ha]
  · have hxpos : 0 < x := by linarith
    by_cases hhalf : a / 2 ≤ x
    · rw [truncatedPowerFloor_eq_of_half_le ha hhalf]
      exact hxpos
    · have hθ : Real.smoothTransition ((x - a / 4) / (a / 4)) ≤ 1 :=
        Real.smoothTransition.le_one _
      have hθ0 : 0 ≤ Real.smoothTransition ((x - a / 4) / (a / 4)) :=
        Real.smoothTransition.nonneg _
      rw [truncatedPowerFloor]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ0
        (le_of_lt (by linarith : x - a / 2 < 0))]

private theorem truncatedPowerLowerCutoff_nonneg (a x : ℝ) :
    0 ≤ truncatedPowerLowerCutoff a x :=
  Real.smoothTransition.nonneg _

private theorem truncatedPowerLowerCutoff_le_one (a x : ℝ) :
    truncatedPowerLowerCutoff a x ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem truncatedPowerLowerCutoff_eq_zero {a x : ℝ} (ha : 0 < a)
    (hx : x ≤ a / 2) : truncatedPowerLowerCutoff a x = 0 := by
  have harg : (x - a / 2) / (a / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)
  rw [truncatedPowerLowerCutoff, Real.smoothTransition.zero_of_nonpos harg]

private theorem truncatedPowerLowerCutoff_eq_one {a x : ℝ} (ha : 0 < a)
    (hx : 3 * a / 4 ≤ x) : truncatedPowerLowerCutoff a x = 1 := by
  rw [truncatedPowerLowerCutoff]
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (by positivity : 0 < a / 4)]
  linarith

private theorem truncatedPowerUpperCutoff_nonneg (M x : ℝ) :
    0 ≤ truncatedPowerUpperCutoff M x := by
  rw [truncatedPowerUpperCutoff]
  linarith [Real.smoothTransition.le_one (x / M - 1)]

private theorem truncatedPowerUpperCutoff_le_one (M x : ℝ) :
    truncatedPowerUpperCutoff M x ≤ 1 := by
  rw [truncatedPowerUpperCutoff]
  linarith [Real.smoothTransition.nonneg (x / M - 1)]

private theorem truncatedPowerUpperCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ≤ M) : truncatedPowerUpperCutoff M x = 1 := by
  rw [truncatedPowerUpperCutoff, Real.smoothTransition.zero_of_nonpos]
  · ring_nf
  · rw [sub_nonpos, div_le_one hM]
    linarith

private theorem truncatedPowerUpperCutoff_eq_zero_of_twoM_le {M x : ℝ}
    (hM : 0 < M) (hx : 2 * M ≤ x) : truncatedPowerUpperCutoff M x = 0 := by
  rw [truncatedPowerUpperCutoff]
  have harg : 1 ≤ x / M - 1 := by
    have hdiv : 2 ≤ x / M := (le_div_iff₀ hM).2 hx
    linarith
  rw [Real.smoothTransition.one_of_one_le harg]
  ring_nf

private theorem truncatedPowerUpperCutoff_mono {M₁ M₂ x : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM : M₁ ≤ M₂) :
    truncatedPowerUpperCutoff M₁ x ≤ truncatedPowerUpperCutoff M₂ x := by
  by_cases hx : x ≤ 0
  · have h₁ : x / M₁ - 1 ≤ 0 := by
      have := div_nonpos_of_nonpos_of_nonneg hx hM₁.le
      linarith
    have h₂ : x / M₂ - 1 ≤ 0 := by
      have := div_nonpos_of_nonpos_of_nonneg hx hM₂.le
      linarith
    change 1 - Real.smoothTransition (x / M₁ - 1) ≤
      1 - Real.smoothTransition (x / M₂ - 1)
    rw [Real.smoothTransition.zero_of_nonpos h₁,
      Real.smoothTransition.zero_of_nonpos h₂]
  · have hx' : 0 ≤ x := le_of_lt (lt_of_not_ge hx)
    have hratio : x / M₂ ≤ x / M₁ := by
      rw [div_le_div_iff₀ hM₂ hM₁]
      nlinarith [mul_nonneg hx' (sub_nonneg.mpr hM)]
    have hcut := Real.smoothTransition.monotone (sub_le_sub_right hratio 1)
    unfold truncatedPowerUpperCutoff
    linarith

private theorem truncatedPowerCurvature_nonneg {a p M x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) : 0 ≤ truncatedPowerCurvature a p M x := by
  unfold truncatedPowerCurvature
  have hcoef : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
  have hpow : 0 ≤ Real.rpow (truncatedPowerFloor a x) (p - 2) :=
    (Real.rpow_pos_of_pos (truncatedPowerFloor_pos ha x) (p - 2)).le
  exact mul_nonneg (mul_nonneg (mul_nonneg hcoef hpow)
    (truncatedPowerLowerCutoff_nonneg a x)) (truncatedPowerUpperCutoff_nonneg M x)

private theorem truncatedPowerCurvature_eq_of_ge {a p M x : ℝ}
    (ha : 0 < a) (_hp : 1 ≤ p) (hx : a ≤ x) :
    truncatedPowerCurvature a p M x =
      p * (p - 1) * Real.rpow x (p - 2) * truncatedPowerUpperCutoff M x := by
  unfold truncatedPowerCurvature
  rw [truncatedPowerFloor_eq_of_half_le ha (by linarith),
    truncatedPowerLowerCutoff_eq_one ha (by nlinarith)]
  ring_nf

private theorem truncatedPowerCurvature_eq_power_of_le {a p M x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hax : a ≤ x) (hxM : x ≤ M) :
    truncatedPowerCurvature a p M x = p * (p - 1) * Real.rpow x (p - 2) := by
  rw [truncatedPowerCurvature_eq_of_ge ha hp hax,
    truncatedPowerUpperCutoff_eq_one (by linarith : 0 < M) hxM]
  ring_nf

private theorem truncatedPowerCurvature_eq_zero_of_le {a p M x : ℝ}
    (ha : 0 < a) (hx : x ≤ a / 2) : truncatedPowerCurvature a p M x = 0 := by
  unfold truncatedPowerCurvature
  rw [truncatedPowerLowerCutoff_eq_zero ha hx]
  ring_nf

private theorem truncatedPowerCurvature_eq_zero_of_twoM_le {a p M x : ℝ}
    (_ha : 0 < a) (hM : 0 < M) (hx : 2 * M ≤ x) :
    truncatedPowerCurvature a p M x = 0 := by
  unfold truncatedPowerCurvature
  rw [truncatedPowerUpperCutoff_eq_zero_of_twoM_le hM hx]
  ring_nf

private theorem truncatedPowerCurvature_support_subset {a p M : ℝ}
    (ha : 0 < a) (hM : a < M) :
    Function.support (truncatedPowerCurvature a p M) ⊆ Set.Icc (a / 2) (2 * M) := by
  intro x hx
  by_contra hnot
  have hnot' : x < a / 2 ∨ 2 * M < x := by
    by_cases hlow : x < a / 2
    · exact Or.inl hlow
    · right
      have hleft : a / 2 ≤ x := le_of_not_gt hlow
      have hright : ¬ 2 * M ≥ x := by
        intro hright
        exact hnot ⟨hleft, hright⟩
      exact lt_of_not_ge hright
  have hzero : truncatedPowerCurvature a p M x = 0 := by
    rcases hnot' with hlow | hhigh
    · exact truncatedPowerCurvature_eq_zero_of_le ha (le_of_lt hlow)
    · exact truncatedPowerCurvature_eq_zero_of_twoM_le ha (by linarith) (le_of_lt hhigh)
  exact hx (by simp [hzero])

private theorem truncatedPowerCurvature_hasCompactSupport {a p M : ℝ}
    (ha : 0 < a) (hM : a < M) : HasCompactSupport (truncatedPowerCurvature a p M) := by
  change IsCompact (closure (Function.support (truncatedPowerCurvature a p M)))
  apply isCompact_Icc.of_isClosed_subset isClosed_closure
  exact closure_minimal (truncatedPowerCurvature_support_subset ha hM) isClosed_Icc

private theorem truncatedPowerCurvature_le_power {a p M x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hax : a ≤ x) :
    truncatedPowerCurvature a p M x ≤ p * (p - 1) * Real.rpow x (p - 2) := by
  rw [truncatedPowerCurvature_eq_of_ge ha hp hax]
  have hc : 0 ≤ truncatedPowerUpperCutoff M x := truncatedPowerUpperCutoff_nonneg M x
  have hc' : truncatedPowerUpperCutoff M x ≤ 1 := truncatedPowerUpperCutoff_le_one M x
  have hcoef : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
  have hpow : 0 ≤ Real.rpow x (p - 2) := (Real.rpow_pos_of_pos (by linarith) _).le
  nlinarith [mul_le_mul_of_nonneg_left hc' (mul_nonneg hcoef hpow)]

private theorem truncatedPowerCurvature_le_power_on_lower_interval {a p M x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hxa : a / 2 ≤ x) :
    truncatedPowerCurvature a p M x ≤ truncatedPowerReferenceCurvature p x := by
  unfold truncatedPowerCurvature truncatedPowerReferenceCurvature
  rw [truncatedPowerFloor_eq_of_half_le ha hxa]
  have hl : truncatedPowerLowerCutoff a x ≤ 1 := truncatedPowerLowerCutoff_le_one a x
  have hl0 : 0 ≤ truncatedPowerLowerCutoff a x := truncatedPowerLowerCutoff_nonneg a x
  have hu : truncatedPowerUpperCutoff M x ≤ 1 := truncatedPowerUpperCutoff_le_one M x
  have hu0 : 0 ≤ truncatedPowerUpperCutoff M x := truncatedPowerUpperCutoff_nonneg M x
  have hc : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
  have hr : 0 ≤ Real.rpow x (-2 + p) :=
    (Real.rpow_pos_of_pos (by linarith [ha, hxa]) _).le
  have hexp : p - 2 = -2 + p := by ring_nf
  rw [hexp]
  calc
    p * (p - 1) * Real.rpow x (-2 + p) *
        truncatedPowerLowerCutoff a x * truncatedPowerUpperCutoff M x =
        (p * (p - 1) * Real.rpow x (-2 + p) *
          truncatedPowerLowerCutoff a x) * truncatedPowerUpperCutoff M x := by ring_nf
    _ ≤ p * (p - 1) * Real.rpow x (-2 + p) *
        truncatedPowerLowerCutoff a x := by
      calc
        p * (p - 1) * Real.rpow x (-2 + p) *
            truncatedPowerLowerCutoff a x * truncatedPowerUpperCutoff M x ≤
          (p * (p - 1) * Real.rpow x (-2 + p) *
            truncatedPowerLowerCutoff a x) * 1 :=
          mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg hc hr) hl0)
        _ = _ := by ring_nf
    _ ≤ p * (p - 1) * Real.rpow x (-2 + p) :=
      calc
        p * (p - 1) * Real.rpow x (-2 + p) *
            truncatedPowerLowerCutoff a x ≤
          p * (p - 1) * Real.rpow x (-2 + p) * 1 :=
          mul_le_mul_of_nonneg_left hl (mul_nonneg hc hr)
        _ = _ := by ring_nf

private theorem truncatedPowerReferenceCurvature_continuousOn {a p : ℝ}
    (ha : 0 < a) :
    ContinuousOn (truncatedPowerReferenceCurvature p) (Set.Icc (a / 2) a) := by
  have hn : ∀ x ∈ Set.Icc (a / 2) a, x ≠ 0 := by
    intro x hx
    exact ne_of_gt (by linarith [ha, hx.1])
  unfold truncatedPowerReferenceCurvature
  change ContinuousOn (fun x : ℝ => p * (p - 1) * x ^ (p - 2)) _
  have hpow : ContinuousOn (fun x : ℝ => x ^ (p - 2)) (Set.Icc (a / 2) a) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hn x hx)
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    hpow.const_mul (p * (p - 1))

private theorem truncatedPowerReferenceCurvature_integral {a p : ℝ}
    (ha : 0 < a) (_hp : 1 ≤ p) :
    (∫ x in a / 2..a, truncatedPowerReferenceCurvature p x) =
      truncatedPowerReferenceSlope p a - truncatedPowerReferenceSlope p (a / 2) := by
  have hderiv : ∀ x ∈ Set.uIcc (a / 2) a,
      HasDerivAt (truncatedPowerReferenceSlope p)
        (truncatedPowerReferenceCurvature p x) x := by
    intro x hx
    have hxpos : 0 < x := by
      have hx' : x ∈ Set.Icc (a / 2) a := by
        rw [← Set.uIcc_of_le (by linarith [ha])]
        exact hx
      linarith [ha, hx'.1]
    have h := Real.hasDerivAt_rpow_const (x := x) (p := p - 1)
      (Or.inl (ne_of_gt hxpos))
    have hexp : p - 1 - 1 = p - 2 := by ring_nf
    convert HasDerivAt.const_mul p h using 1
    · funext y
      rfl
    · dsimp [truncatedPowerReferenceCurvature]
      rw [show p - 2 = -2 + p by ring_nf]
      ring_nf
  have hint : IntervalIntegrable (truncatedPowerReferenceCurvature p) volume (a / 2) a :=
    (truncatedPowerReferenceCurvature_continuousOn ha).intervalIntegrable_of_Icc
      (by linarith [ha])
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private theorem truncatedPowerCurvature_contDiff (a p M : ℝ) :
    0 < a → ContDiff ℝ ∞ (truncatedPowerCurvature a p M) := by
  intro ha
  unfold truncatedPowerCurvature truncatedPowerFloor truncatedPowerLowerCutoff
    truncatedPowerUpperCutoff
  have hf : ContDiff ℝ ∞ (fun x : ℝ =>
      a / 2 + Real.smoothTransition ((x - a / 4) / (a / 4)) * (x - a / 2)) := by
    fun_prop
  have hfp : ∀ x, (a / 2 + Real.smoothTransition
      ((x - a / 4) / (a / 4)) * (x - a / 2)) ≠ 0 := by
    intro x
    exact ne_of_gt (truncatedPowerFloor_pos ha x)
  have hp := hf.rpow_const_of_ne (p := p - 2) hfp
  have hl : ContDiff ℝ ∞ (fun x : ℝ =>
      Real.smoothTransition ((x - a / 2) / (a / 4))) := by
    fun_prop
  have hu : ContDiff ℝ ∞ (fun x : ℝ =>
      1 - Real.smoothTransition (x / M - 1)) := by
    fun_prop
  exact contDiff_const.mul hp |>.mul hl |>.mul hu

private theorem truncatedPowerCurvature_continuous {a p M : ℝ} (ha : 0 < a) :
    Continuous (truncatedPowerCurvature a p M) :=
  (truncatedPowerCurvature_contDiff a p M ha).continuous

private theorem truncatedPowerSlope_floor_nonneg {a p M : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) :
    0 ≤ truncatedPowerSlope a p M (a / 2) := by
  have hc : Continuous (truncatedPowerCurvature a p M) :=
    (truncatedPowerCurvature_contDiff a p M ha).continuous
  have hcurvInt : IntervalIntegrable (truncatedPowerCurvature a p M) volume (a / 2) a :=
    hc.intervalIntegrable (a / 2) a
  have hrefCont := truncatedPowerReferenceCurvature_continuousOn (a := a) (p := p) ha
  have hrefInt : IntervalIntegrable (truncatedPowerReferenceCurvature p) volume (a / 2) a :=
    hrefCont.intervalIntegrable_of_Icc (by linarith [ha])
  have hle :
      (∫ t in a / 2..a, truncatedPowerCurvature a p M t) ≤
        ∫ t in a / 2..a, truncatedPowerReferenceCurvature p t := by
    apply intervalIntegral.integral_mono_on (by linarith [ha]) hcurvInt hrefInt
    intro t ht
    exact truncatedPowerCurvature_le_power_on_lower_interval ha hp ht.1
  have hRef := truncatedPowerReferenceCurvature_integral ha hp
  have hRef' :
      (∫ t in a / 2..a, truncatedPowerReferenceCurvature p t) =
        p * Real.rpow a (p - 1) - p * Real.rpow (a / 2) (p - 1) := by
    simpa [truncatedPowerReferenceSlope, Real.rpow_eq_pow] using hRef
  have hSlope : truncatedPowerSlope a p M (a / 2) =
      p * Real.rpow a (p - 1) -
        ∫ t in a / 2..a, truncatedPowerCurvature a p M t := by
    unfold truncatedPowerSlope
    rw [intervalIntegral.integral_symm (a / 2) a]
    rfl
  rw [hSlope]
  have hpow : 0 ≤ Real.rpow (a / 2) (p - 1) :=
    (Real.rpow_pos_of_pos (by linarith [ha]) _).le
  have htail : 0 ≤ p * Real.rpow (a / 2) (p - 1) :=
    mul_nonneg (by linarith [hp]) hpow
  rw [hRef'] at hle
  linarith

private theorem truncatedPowerSlope_hasDerivAt {a p M x : ℝ} (ha : 0 < a) :
    HasDerivAt (truncatedPowerSlope a p M)
      (truncatedPowerCurvature a p M x) x := by
  unfold truncatedPowerSlope
  have hc := truncatedPowerCurvature_continuous (a := a) (p := p) (M := M) ha
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt).const_add
        (p * Real.rpow a (p - 1))

private theorem truncatedPowerSlope_deriv {a p M : ℝ} (ha : 0 < a) :
    deriv (truncatedPowerSlope a p M) = truncatedPowerCurvature a p M := by
  funext x
  exact (truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M) (x := x) ha).deriv

private theorem truncatedPowerReferenceSlope_hasDerivAt {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (truncatedPowerReferenceSlope p)
      (truncatedPowerReferenceCurvature p x) x := by
  have h := Real.hasDerivAt_rpow_const (x := x) (p := p - 1)
    (Or.inl (ne_of_gt hx))
  have hexp : p - 1 - 1 = p - 2 := by ring_nf
  convert HasDerivAt.const_mul p h using 1
  · funext y
    rfl
  · dsimp [truncatedPowerReferenceCurvature]
    rw [hexp]
    ring_nf

private theorem truncatedPowerSlope_eq_reference_of_between {a p M x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hax : a ≤ x) (hxM : x ≤ M) :
    truncatedPowerSlope a p M x = truncatedPowerReferenceSlope p x := by
  let D : ℝ → ℝ := fun y => truncatedPowerReferenceSlope p y -
    truncatedPowerSlope a p M y
  have hD : ∀ t ∈ Set.uIcc a x, HasDerivAt D 0 t := by
    intro t ht
    have ht' : t ∈ Set.Icc a x := by
      rw [← Set.uIcc_of_le hax]
      exact ht
    have href := truncatedPowerReferenceSlope_hasDerivAt (p := p) (x := t)
      (by linarith [ha, ht'.1])
    have hslope := truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M)
      (x := t) ha
    have hcurv := truncatedPowerCurvature_eq_power_of_le ha hp ht'.1
      (ht'.2.trans hxM)
    have hcurv' : truncatedPowerCurvature a p M t = truncatedPowerReferenceCurvature p t := by
      simpa [truncatedPowerReferenceCurvature, Real.rpow_eq_pow] using hcurv
    convert href.sub hslope using 1
    rw [hcurv']
    ring_nf
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    (show IntervalIntegrable (fun _ : ℝ => 0) volume a x by simp)
  have hDa : D a = 0 := by
    dsimp [D, truncatedPowerReferenceSlope]
    simp [truncatedPowerSlope, intervalIntegral.integral_same]
  have hFTC' : 0 = D x - D a := by simpa using hFTC
  rw [hDa] at hFTC'
  have hDx : D x = 0 := by linarith
  dsimp [D] at hDx
  linarith

private theorem truncatedPowerSlope_eq_floor_of_le {a p M x : ℝ}
    (ha : 0 < a) (hx : x ≤ a / 2) :
    truncatedPowerSlope a p M x = truncatedPowerSlope a p M (a / 2) := by
  have hc : Continuous (truncatedPowerCurvature a p M) :=
    (truncatedPowerCurvature_contDiff a p M ha).continuous
  have hzero :
      (∫ t in a / 2..x, truncatedPowerCurvature a p M t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [] with t ht
    rw [Set.uIoc_of_ge hx] at ht
    exact truncatedPowerCurvature_eq_zero_of_le ha ht.2
  have hparts := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (a / 2))
    (hc.intervalIntegrable (μ := volume) (a / 2) x)
  unfold truncatedPowerSlope
  rw [← hparts, hzero, add_zero]

private theorem truncatedPowerSlope_eq_ceiling_of_le {a p M x : ℝ}
    (ha : 0 < a) (hM : a < M) (hx : 2 * M ≤ x) :
    truncatedPowerSlope a p M x = truncatedPowerSlope a p M (2 * M) := by
  have hMpos : 0 < M := by linarith
  have hzero :
      (∫ t in 2 * M..x, truncatedPowerCurvature a p M t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [] with t ht
    rw [Set.uIoc_of_le hx] at ht
    exact truncatedPowerCurvature_eq_zero_of_twoM_le ha hMpos (le_of_lt ht.1)
  have hc : Continuous (truncatedPowerCurvature a p M) :=
    truncatedPowerCurvature_continuous ha
  have hparts := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (2 * M))
    (hc.intervalIntegrable (μ := volume) (2 * M) x)
  unfold truncatedPowerSlope
  rw [← hparts, hzero, add_zero]

private theorem truncatedPowerCurvature_abs_bound {a p M : ℝ}
    (ha : 0 < a) (hM : a < M) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x, |truncatedPowerCurvature a p M x| ≤ C₂ := by
  have hc := truncatedPowerCurvature_continuous (a := a) (p := p) (M := M) ha
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support
    (truncatedPowerCurvature_hasCompactSupport ha hM)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  have h := hC x
  simpa [Real.norm_eq_abs] using le_trans h (le_max_left C 0)

private theorem truncatedPowerSlope_abs_bound {a p M : ℝ}
    (ha : 0 < a) (hM : a < M) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x, |truncatedPowerSlope a p M x| ≤ C₁ := by
  have hs : Continuous (truncatedPowerSlope a p M) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M)
      (x := x) ha).differentiableAt.continuousAt
  have habs : Continuous (fun x => |truncatedPowerSlope a p M x|) :=
    continuous_abs.comp hs
  have hcompact : IsCompact (Set.Icc (a / 2) (2 * M)) := isCompact_Icc
  have hbdd : BddAbove
      ((fun x => |truncatedPowerSlope a p M x|) '' Set.Icc (a / 2) (2 * M)) :=
    hcompact.bddAbove_image habs.continuousOn
  obtain ⟨C, hC⟩ := bddAbove_def.mp hbdd
  have hbase : ∀ x ∈ Set.Icc (a / 2) (2 * M),
      |truncatedPowerSlope a p M x| ≤ max C 0 := by
    intro x hx
    exact le_trans (hC _ (Set.mem_image_of_mem _ hx)) (le_max_left C 0)
  let C₁ := max (max C 0)
    (max |truncatedPowerSlope a p M (a / 2)|
      |truncatedPowerSlope a p M (2 * M)|)
  refine ⟨C₁, by positivity, ?_⟩
  intro x
  by_cases hlow : x ≤ a / 2
  · rw [truncatedPowerSlope_eq_floor_of_le ha hlow]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · by_cases hhigh : 2 * M ≤ x
    · rw [truncatedPowerSlope_eq_ceiling_of_le ha hM hhigh]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · have hxlow : a / 2 ≤ x := le_of_not_ge hlow
      have hxhigh : x ≤ 2 * M := le_of_not_ge hhigh
      exact le_trans (hbase x ⟨hxlow, hxhigh⟩)
        (le_max_left (max C 0) _)

private theorem truncatedPowerSlope_nonneg {a p M : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (x : ℝ) : 0 ≤ truncatedPowerSlope a p M x := by
  have hmono : Monotone (truncatedPowerSlope a p M) := by
    apply monotone_of_deriv_nonneg (fun x =>
      (truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M) (x := x) ha).differentiableAt)
    intro x
    rw [truncatedPowerSlope_deriv ha]
    exact truncatedPowerCurvature_nonneg ha hp
  by_cases hx : x ≤ a / 2
  · rw [truncatedPowerSlope_eq_floor_of_le ha hx]
    exact truncatedPowerSlope_floor_nonneg ha hp
  · have hx' : a / 2 ≤ x := le_of_not_ge hx
    exact le_trans (truncatedPowerSlope_floor_nonneg ha hp) (hmono hx')

private theorem truncatedPowerBeta_hasDerivAt {a p M x : ℝ} (ha : 0 < a) :
    HasDerivAt (truncatedPowerBeta a p M) (truncatedPowerSlope a p M x) x := by
  unfold truncatedPowerBeta
  have hslope : Continuous (truncatedPowerSlope a p M) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M)
      (x := x) ha).differentiableAt.continuousAt
  exact (intervalIntegral.integral_hasDerivAt_right (hslope.intervalIntegrable a x)
      (hslope.stronglyMeasurableAtFilter volume (𝓝 x)) hslope.continuousAt).const_add
        (Real.rpow a p)

private theorem truncatedPowerBeta_deriv {a p M : ℝ} (ha : 0 < a) :
    deriv (truncatedPowerBeta a p M) = truncatedPowerSlope a p M := by
  funext x
  exact (truncatedPowerBeta_hasDerivAt (a := a) (p := p) (M := M) (x := x) ha).deriv

private theorem truncatedPowerBeta_eq_power_of_between {a p M x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hax : a ≤ x) (hxM : x ≤ M) :
    truncatedPowerBeta a p M x = Real.rpow x p := by
  let D : ℝ → ℝ := fun y => y ^ p - truncatedPowerBeta a p M y
  have hD : ∀ t ∈ Set.uIcc a x, HasDerivAt D 0 t := by
    intro t ht
    have ht' : t ∈ Set.Icc a x := by
      rw [← Set.uIcc_of_le hax]
      exact ht
    have href := Real.hasDerivAt_rpow_const (x := t) (p := p)
      (Or.inl (ne_of_gt (by linarith [ha, ht'.1])))
    have hβ := truncatedPowerBeta_hasDerivAt (a := a) (p := p) (M := M)
      (x := t) ha
    have hslope := truncatedPowerSlope_eq_reference_of_between ha hp ht'.1
      (ht'.2.trans hxM)
    convert href.sub hβ using 1
    · rw [hslope]
      dsimp [truncatedPowerReferenceSlope]
      ring_nf
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    (show IntervalIntegrable (fun _ : ℝ => 0) volume a x by simp)
  have hDa : D a = 0 := by
    dsimp [D]
    simp [truncatedPowerBeta, intervalIntegral.integral_same, Real.rpow_eq_pow]
  have hFTC' : 0 = D x - D a := by simpa using hFTC
  rw [hDa] at hFTC'
  have hDx : D x = 0 := by linarith
  dsimp [D] at hDx
  have hEq : x ^ p = truncatedPowerBeta a p M x := sub_eq_zero.mp hDx
  simpa [Real.rpow_eq_pow] using hEq.symm

private theorem truncatedPowerSlope_le_reference {a p M x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hax : a ≤ x) :
    truncatedPowerSlope a p M x ≤ truncatedPowerReferenceSlope p x := by
  have hc : Continuous (truncatedPowerCurvature a p M) :=
    truncatedPowerCurvature_continuous ha
  have hr : ContinuousOn (truncatedPowerReferenceCurvature p) (Set.Icc a x) := by
    have hpos : ∀ y ∈ Set.Icc a x, y ≠ 0 := by
      intro y hy
      exact ne_of_gt (by linarith [ha, hy.1])
    unfold truncatedPowerReferenceCurvature
    change ContinuousOn (fun y : ℝ => p * (p - 1) * y ^ (p - 2)) _
    have hpow : ContinuousOn (fun y : ℝ => y ^ (p - 2)) (Set.Icc a x) :=
      continuousOn_id.rpow_const fun y hy => Or.inl (hpos y hy)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hpow.const_mul (p * (p - 1))
  have hInt :
      (∫ t in a..x, truncatedPowerCurvature a p M t) ≤
        ∫ t in a..x, truncatedPowerReferenceCurvature p t := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable a x)
      (hr.intervalIntegrable_of_Icc hax)
    intro t ht
    have ht' : t ∈ Set.Icc a x := by
      simpa [Set.uIcc_of_le hax] using ht
    have hle := truncatedPowerCurvature_le_power (M := M) ha hp ht'.1
    have hpow : Real.rpow t (p - 2) = t ^ (p - 2) := rfl
    simpa [truncatedPowerReferenceCurvature, hpow] using hle
  have hRef := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := truncatedPowerReferenceSlope p)
    (f' := truncatedPowerReferenceCurvature p)
    (fun t ht => by
      have ht' : t ∈ Set.Icc a x := by
        simpa [Set.uIcc_of_le hax] using ht
      exact truncatedPowerReferenceSlope_hasDerivAt (p := p) (x := t)
        (by linarith [ha, ht'.1]))
    (hr.intervalIntegrable_of_Icc hax)
  have hRef' :
      (∫ t in a..x, truncatedPowerReferenceCurvature p t) =
        truncatedPowerReferenceSlope p x - truncatedPowerReferenceSlope p a := by
    exact hRef
  unfold truncatedPowerSlope
  rw [hRef'] at hInt
  dsimp [truncatedPowerReferenceSlope] at hInt ⊢
  linarith

private theorem truncatedPowerBeta_le_power {a p M x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hax : a ≤ x) :
    truncatedPowerBeta a p M x ≤ Real.rpow x p := by
  have hslope : Continuous (truncatedPowerSlope a p M) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M)
      (x := y) ha).differentiableAt.continuousAt
  have href : Continuous (truncatedPowerReferenceSlope p) := by
    unfold truncatedPowerReferenceSlope
    fun_prop
  have hInt :
      (∫ t in a..x, truncatedPowerSlope a p M t) ≤
        ∫ t in a..x, truncatedPowerReferenceSlope p t := by
    apply intervalIntegral.integral_mono_on (by linarith) (hslope.intervalIntegrable a x)
      (href.intervalIntegrable a x)
    intro t ht
    have ht' : t ∈ Set.Icc a x := by
      simpa [Set.uIcc_of_le hax] using ht
    exact truncatedPowerSlope_le_reference ha hp ht'.1
  have hRef := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => Real.rpow y p)
    (f' := truncatedPowerReferenceSlope p)
    (fun t ht => by
      have ht' : t ∈ Set.Icc a x := by
        simpa [Set.uIcc_of_le hax] using ht
      exact (Real.hasDerivAt_rpow_const (x := t) (p := p)
        (Or.inl (ne_of_gt (by linarith [ha, ht'.1])))).congr_deriv
          (by simp [truncatedPowerReferenceSlope]))
    (href.intervalIntegrable a x)
  have hRef' :
      (∫ t in a..x, truncatedPowerReferenceSlope p t) =
        Real.rpow x p - Real.rpow a p := hRef
  unfold truncatedPowerBeta
  rw [hRef'] at hInt
  linarith

private theorem truncatedPowerCurvature_mono_M {a p M₁ M₂ x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hM₁ : a < M₁) (hM : M₁ ≤ M₂) :
    truncatedPowerCurvature a p M₁ x ≤ truncatedPowerCurvature a p M₂ x := by
  unfold truncatedPowerCurvature
  have hcoeff : 0 ≤ p * (p - 1) *
      Real.rpow (truncatedPowerFloor a x) (p - 2) * truncatedPowerLowerCutoff a x :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      ((Real.rpow_pos_of_pos (truncatedPowerFloor_pos ha x) _).le))
      (truncatedPowerLowerCutoff_nonneg a x)
  exact mul_le_mul_of_nonneg_left
    (truncatedPowerUpperCutoff_mono (by linarith) (by linarith) hM (x := x)) hcoeff

private theorem truncatedPowerSlope_mono_M {a p M₁ M₂ x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hM₁ : a < M₁) (hM : M₁ ≤ M₂)
    (hax : a ≤ x) :
    truncatedPowerSlope a p M₁ x ≤ truncatedPowerSlope a p M₂ x := by
  have hInt :
      (∫ t in a..x, truncatedPowerCurvature a p M₁ t) ≤
        ∫ t in a..x, truncatedPowerCurvature a p M₂ t := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((truncatedPowerCurvature_continuous ha).intervalIntegrable a x)
      ((truncatedPowerCurvature_continuous ha).intervalIntegrable a x)
    intro t ht
    exact truncatedPowerCurvature_mono_M ha hp hM₁ hM (x := t)
  unfold truncatedPowerSlope
  linarith

private theorem truncatedPowerBeta_mono_M {a p M₁ M₂ x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hM₁ : a < M₁) (hM : M₁ ≤ M₂)
    (hax : a ≤ x) :
    truncatedPowerBeta a p M₁ x ≤ truncatedPowerBeta a p M₂ x := by
  have hs₁ : Continuous (truncatedPowerSlope a p M₁) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M₁)
      (x := y) ha).differentiableAt.continuousAt
  have hs₂ : Continuous (truncatedPowerSlope a p M₂) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M₂)
      (x := y) ha).differentiableAt.continuousAt
  have hInt :
      (∫ t in a..x, truncatedPowerSlope a p M₁ t) ≤
        ∫ t in a..x, truncatedPowerSlope a p M₂ t := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (hs₁.intervalIntegrable a x) (hs₂.intervalIntegrable a x)
    intro t ht
    have ht' : t ∈ Set.Icc a x := by simpa [Set.uIcc_of_le hax] using ht
    exact truncatedPowerSlope_mono_M ha hp hM₁ hM ht'.1
  unfold truncatedPowerBeta
  linarith

private theorem truncatedPowerBeta_nonneg {a p M x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hax : a ≤ x) :
    0 ≤ truncatedPowerBeta a p M x := by
  have hmono : Monotone (truncatedPowerBeta a p M) := by
    apply monotone_of_deriv_nonneg
      (fun y => (truncatedPowerBeta_hasDerivAt (a := a) (p := p) (M := M)
        (x := y) ha).differentiableAt)
    intro y
    rw [truncatedPowerBeta_deriv ha]
    exact truncatedPowerSlope_nonneg ha hp y
  have hfloor : truncatedPowerBeta a p M a = Real.rpow a p := by
    simp [truncatedPowerBeta]
  have hmx := hmono hax
  rw [hfloor] at hmx
  exact le_trans (Real.rpow_pos_of_pos ha p).le hmx

private theorem truncatedPowerBeta_at_floor {a p M : ℝ} :
    truncatedPowerBeta a p M a = Real.rpow a p := by
  simp [truncatedPowerBeta]

private theorem truncatedPowerBeta_deriv_at_floor {a p M : ℝ} (ha : 0 < a) :
    deriv (truncatedPowerBeta a p M) a = p * Real.rpow a (p - 1) := by
  rw [truncatedPowerBeta_deriv ha]
  simp [truncatedPowerSlope]

private theorem truncatedPowerRpowDeriv2 {p x : ℝ} (_hp : 1 ≤ p) (_hx : 0 < x) :
    deriv (deriv (fun y : ℝ => Real.rpow y p)) x =
      p * (p - 1) * Real.rpow x (p - 2) := by
  change deriv (deriv (fun y : ℝ => y ^ p)) x = p * (p - 1) * x ^ (p - 2)
  have hderiv : deriv (fun y : ℝ => y ^ p) =
      fun y => p * y ^ (p - 1) := by
    funext y
    exact Real.deriv_rpow_const y p
  rw [hderiv, deriv_const_mul_field]
  rw [Real.deriv_rpow_const x (p - 1)]
  ring_nf

private theorem truncatedPowerBeta_contDiff {a p M : ℝ} (ha : 0 < a) :
    ContDiff ℝ 2 (truncatedPowerBeta a p M) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (truncatedPowerBeta_hasDerivAt (a := a) (p := p) (M := M)
      (x := x) ha).differentiableAt, ?_, ?_⟩
  · simp
  · rw [truncatedPowerBeta_deriv ha]
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M)
        (x := x) ha).differentiableAt, ?_⟩
    rw [truncatedPowerSlope_deriv ha]
    exact truncatedPowerCurvature_continuous ha

private theorem truncatedPowerBeta_convex {a p M : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (truncatedPowerBeta a p M) := by
  have hmono : Monotone (deriv (truncatedPowerBeta a p M)) := by
    rw [truncatedPowerBeta_deriv ha]
    apply monotone_of_deriv_nonneg
      (fun y => (truncatedPowerSlope_hasDerivAt (a := a) (p := p) (M := M)
        (x := y) ha).differentiableAt)
    intro y
    rw [truncatedPowerSlope_deriv ha]
    exact truncatedPowerCurvature_nonneg ha hp
  apply MonotoneOn.convexOn_of_deriv convex_univ
    (truncatedPowerBeta_contDiff ha).continuous.continuousOn
    ((truncatedPowerBeta_contDiff ha).differentiable (by norm_num)).differentiableOn
  simpa using hmono.monotoneOn Set.univ

private theorem truncatedPowerBeta_monotone {a p M : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) : Monotone (truncatedPowerBeta a p M) := by
  apply monotone_of_deriv_nonneg
    (fun y => (truncatedPowerBeta_hasDerivAt (a := a) (p := p) (M := M)
      (x := y) ha).differentiableAt)
  intro y
  rw [truncatedPowerBeta_deriv ha]
  exact truncatedPowerSlope_nonneg ha hp y

private theorem truncatedPowerBeta_derivative_bounds {a p M : ℝ}
    (ha : 0 < a) (hM : a < M) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x, |deriv (truncatedPowerBeta a p M) x| ≤ C₁) ∧
      (∀ x, |deriv (deriv (truncatedPowerBeta a p M)) x| ≤ C₂) := by
  obtain ⟨C₁, hC₁, hC₁x⟩ := truncatedPowerSlope_abs_bound ha hM
  obtain ⟨C₂, hC₂, hC₂x⟩ := truncatedPowerCurvature_abs_bound ha hM
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_⟩
  · intro x
    rw [truncatedPowerBeta_deriv ha]
    exact hC₁x x
  · intro x
    rw [truncatedPowerBeta_deriv ha, truncatedPowerSlope_deriv ha]
    exact hC₂x x

private theorem truncatedPowerBeta_tendsto_power {a p x : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hax : a ≤ x) :
    Tendsto (fun M => truncatedPowerBeta a p M x) atTop (nhds (Real.rpow x p)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (max a x)] with M hM
  have hxM : x ≤ M := (le_max_right a x).trans hM
  exact (truncatedPowerBeta_eq_power_of_between ha hp hax hxM).symm

/-- **The truncated powers step in the proof of the local upper bound for kinetic subsolutions**.
Constructs one fixed smooth scalar family with the convexity, monotonicity, bounded-derivative,
power-majorization, cutoff monotonicity, and pointwise limit clauses. -/
theorem truncatedPowerScalarFamily {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) :
    ∃ β : ℝ → ℝ → ℝ,
      (∀ M, a < M → ContDiff ℝ 2 (β M) ∧ ConvexOn ℝ Set.univ (β M) ∧
        Monotone (β M) ∧
        (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          (∀ x, |deriv (β M) x| ≤ C₁) ∧
          (∀ x, |deriv (deriv (β M)) x| ≤ C₂)) ∧
        (∀ x, a ≤ x → 0 ≤ β M x ∧ β M x ≤ x ^ p)) ∧
      (∀ M₁ M₂, a < M₁ → M₁ ≤ M₂ → ∀ x, a ≤ x → β M₁ x ≤ β M₂ x) ∧
      (∀ x, a ≤ x → Tendsto (fun M => β M x) atTop (nhds (x ^ p))) := by
  let β : ℝ → ℝ → ℝ := fun M x => truncatedPowerBeta a p M x
  refine ⟨β, ?_, ?_, ?_⟩
  · intro M hM
    have hC := truncatedPowerBeta_derivative_bounds (a := a) (p := p) (M := M) ha hM
    refine ⟨truncatedPowerBeta_contDiff ha, truncatedPowerBeta_convex ha hp,
      truncatedPowerBeta_monotone ha hp, hC, ?_⟩
    intro x hax
    constructor
    · exact truncatedPowerBeta_nonneg (M := M) ha hp hax
    · have hle := truncatedPowerBeta_le_power (M := M) ha hp hax
      simpa [Real.rpow_eq_pow] using hle
  · intro M₁ M₂ hM₁ hM x hax
    exact truncatedPowerBeta_mono_M ha hp hM₁ hM hax
  · intro x hax
    simpa [Real.rpow_eq_pow] using truncatedPowerBeta_tendsto_power ha hp hax

private theorem truncatedPowerShift_contDiff {a p M : ℝ} (ha : 0 < a) :
    ContDiff ℝ 2 (fun x => truncatedPowerBeta a p M (x + a)) := by
  exact (truncatedPowerBeta_contDiff ha).comp (contDiff_id.add contDiff_const)

private theorem truncatedPowerShift_convex {a p M : ℝ} (ha : 0 < a)
    (hp : 1 ≤ p) : ConvexOn ℝ Set.univ (fun x => truncatedPowerBeta a p M (x + a)) := by
  have hconv := truncatedPowerBeta_convex (a := a) (p := p) (M := M) ha hp
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  have hcomb : r * (x + a) + s * (y + a) = (r * x + s * y) + a := by
    calc
      r * (x + a) + s * (y + a) = r * x + s * y + (r + s) * a := by ring_nf
      _ = (r * x + s * y) + a := by rw [hrs]; ring_nf
  change truncatedPowerBeta a p M (r * x + s * y + a) ≤
    r * truncatedPowerBeta a p M (x + a) + s * truncatedPowerBeta a p M (y + a)
  rw [← hcomb]
  exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) hr hs hrs

private theorem truncatedPowerShift_monotone {a p M : ℝ} (ha : 0 < a)
    (hp : 1 ≤ p) : Monotone (fun x => truncatedPowerBeta a p M (x + a)) := by
  intro x y hxy
  exact truncatedPowerBeta_monotone ha hp (by linarith)

private theorem truncatedPowerShift_deriv {a p M x : ℝ} (_ha : 0 < a) :
    deriv (fun y => truncatedPowerBeta a p M (y + a)) x =
      deriv (truncatedPowerBeta a p M) (x + a) := by
  rw [deriv_comp_add_const]

private theorem truncatedPowerShift_deriv2 {a p M x : ℝ} (ha : 0 < a) :
    deriv (deriv (fun y => truncatedPowerBeta a p M (y + a))) x =
      deriv (deriv (truncatedPowerBeta a p M)) (x + a) := by
  have hderiv : deriv (fun y => truncatedPowerBeta a p M (y + a)) =
      fun y => deriv (truncatedPowerBeta a p M) (y + a) := by
    funext y
    exact truncatedPowerShift_deriv (a := a) (p := p) (M := M) (x := y) ha
  rw [hderiv, deriv_comp_add_const]

private theorem truncatedPowerRenormalizedWeakSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (lam Λ a p : ℝ)
    (ha : 0 < a) (hp : 1 ≤ p) (M : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hf : GKEK.IsWeakSubsolution U A B S f)
    (hM : a < M) :
    GKEK.IsWeakSubsolution U A B
      (fun z => deriv (truncatedPowerBeta a p M) (f z + a) * S z)
      (fun z => truncatedPowerBeta a p M (f z + a)) := by
  let β : ℝ → ℝ := fun x => truncatedPowerBeta a p M (x + a)
  have hβ : ContDiff ℝ 2 β := truncatedPowerShift_contDiff (a := a) (p := p) (M := M) ha
  have hconvex : ConvexOn ℝ Set.univ β :=
    truncatedPowerShift_convex (a := a) (p := p) (M := M) ha hp
  have hmono : Monotone β :=
    truncatedPowerShift_monotone (a := a) (p := p) (M := M) ha hp
  obtain ⟨C₁, C₂, hC₁, hC₂, hC₁x, hC₂x⟩ :=
    truncatedPowerBeta_derivative_bounds (a := a) (p := p) (M := M) ha hM
  have hb₁ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C := by
    refine ⟨C₁, hC₁, ?_⟩
    intro x
    rw [show deriv β x = deriv (truncatedPowerBeta a p M) (x + a) from
      truncatedPowerShift_deriv (a := a) (p := p) (M := M) ha]
    exact hC₁x (x + a)
  have hb₂ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv (deriv β) x| ≤ C := by
    refine ⟨C₂, hC₂, ?_⟩
    intro x
    rw [show deriv (deriv β) x =
      deriv (deriv (truncatedPowerBeta a p M)) (x + a) from
        truncatedPowerShift_deriv2 (a := a) (p := p) (M := M) ha]
    exact hC₂x (x + a)
  obtain ⟨hSmooth, _hPositivePart⟩ :=
    GKEK.Internal.Regularity.renormalization U hU lam Λ A B S f hcoef hf
      β hβ hconvex hmono hb₁ hb₂
  rcases hSmooth with ⟨G, Gβ, _hG, _hGrad, _hAe, hβweak⟩
  have hsource : (fun z => deriv β (f z) * S z) =
      (fun z => deriv (truncatedPowerBeta a p M) (f z + a) * S z) := by
    funext z
    rw [truncatedPowerShift_deriv (a := a) (p := p) (M := M) ha]
  have hvalue : (fun z => β (f z)) =
      (fun z => truncatedPowerBeta a p M (f z + a)) := rfl
  rw [hsource, hvalue] at hβweak
  exact ⟨Gβ, hβweak⟩

private theorem truncatedPowerSourceNormBound {d : ℕ}
    (QR : Set (ℝ × GKEK.Phase d)) (S : ℝ × GKEK.Phase d → ℝ)
    (hS : GKEK.EssentiallyBoundedOn volume Set.univ S) :
    ∀ᵐ z ∂volume.restrict QR,
      |S z| ≤ (eLpNorm S ⊤ (volume.restrict QR)).toReal := by
  change MemLp S ⊤ (volume.restrict Set.univ) at hS
  have hSvol : MemLp S ⊤ volume := by simpa using hS
  have hSQR : MemLp S ⊤ (volume.restrict QR) :=
    hSvol.mono_measure Measure.restrict_le_self
  filter_upwards [ae_le_lpNorm_exponent_top hSQR] with z hz
  simpa [Real.norm_eq_abs, lpNorm] using hz

private theorem truncatedPowerSourcePointwiseBound {a L κ p M : ℝ}
    (hL : 0 ≤ L) (hκ : 0 < κ) (hp : 1 ≤ p) (_hM : a < M) (x Sx : ℝ)
    (hx : a ≤ x) (ha : a = L + κ)
    (hSx : |Sx| ≤ L) :
    0 ≤ truncatedPowerBeta a p M x ∧
      truncatedPowerBeta a p M x ≤ x ^ p ∧
      |deriv (truncatedPowerBeta a p M) x * Sx| ≤ p * x ^ p := by
  have haPos : 0 < a := by rw [ha]; linarith
  have hxPos : 0 < x := lt_of_lt_of_le haPos hx
  have hβnonneg := truncatedPowerBeta_nonneg (M := M) haPos hp hx
  have hβle := truncatedPowerBeta_le_power (M := M) haPos hp hx
  have hdNonneg : 0 ≤ deriv (truncatedPowerBeta a p M) x := by
    rw [truncatedPowerBeta_deriv haPos]
    exact truncatedPowerSlope_nonneg haPos hp x
  have hdle : deriv (truncatedPowerBeta a p M) x ≤ p * x ^ (p - 1) := by
    rw [truncatedPowerBeta_deriv haPos]
    exact truncatedPowerSlope_le_reference haPos hp hx
  have hpow : x ^ (p - 1) * x = x ^ p := by
    calc
      x ^ (p - 1) * x = x ^ ((p - 1) + 1) :=
        (Real.rpow_add_one (ne_of_gt hxPos) (p - 1)).symm
      _ = x ^ p := by congr 1; ring_nf
  refine ⟨hβnonneg, hβle, ?_⟩
  rw [abs_mul, abs_of_nonneg hdNonneg]
  have hLx : L ≤ x := by rw [ha] at hx; linarith
  calc
    deriv (truncatedPowerBeta a p M) x * |Sx| ≤
        deriv (truncatedPowerBeta a p M) x * L :=
      mul_le_mul_of_nonneg_left hSx hdNonneg
    _ ≤ deriv (truncatedPowerBeta a p M) x * x :=
      mul_le_mul_of_nonneg_left hLx hdNonneg
    _ ≤ (p * x ^ (p - 1)) * x :=
      mul_le_mul_of_nonneg_right hdle (le_of_lt hxPos)
    _ = p * x ^ p := by rw [mul_assoc, hpow]

private theorem truncatedPowerOpenCylinder_isOpen {d : ℕ} (R : ℝ) (hR : 0 < R) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  have ht₁ : IsOpen {z : ℝ × GKEK.Phase d | -R ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have ht₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hqcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqopen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.q‖ < R ^ 3} :=
    isOpen_lt (continuous_norm.comp hqcont) continuous_const
  have hpopen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p‖ < R} :=
    isOpen_lt (continuous_norm.comp hpcont) continuous_const
  have hsets : IsOpen ({z : ℝ × GKEK.Phase d | -R ^ 2 < z.1} ∩
      ({z | z.1 < 0} ∩ ({z | ‖z.2.q‖ < R ^ 3} ∩ {z | ‖z.2.p‖ < R}))) :=
    ht₁.inter (ht₂.inter (hqopen.inter hpopen))
  convert hsets using 1
  ext z
  simp [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk]

private theorem truncatedPowerComposedCylinderH {d : ℕ} {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) (f : ℝ × GKEK.Phase d → ℝ)
    (a p M : ℝ) (ha : 0 < a) (_hp : 1 ≤ p) (hM : a < M)
    (hfH : GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f) :
    GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0)
      (fun z => truncatedPowerBeta a p M (f z + a)) := by
  let QR := GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)
  have hQRball : QR ⊆ Metric.ball (0 : ℝ × GKEK.Phase d) 3 := by
    intro z hz
    change z ∈ GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0) at hz
    have hz' : -R ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
        ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R := by
      simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk] using hz
    have hR2 : R ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - R)]
    have hR3 : R ^ 3 ≤ 1 := by
      calc
        R ^ 3 = R ^ 2 * R := by ring
        _ ≤ 1 * 1 := mul_le_mul hR2 hR1 (by positivity) (by positivity)
        _ = 1 := by norm_num
    have htlo : -1 < z.1 := by nlinarith [hz'.1]
    have htt : ‖z.1‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonpos hz'.2.1]
      linarith
    have hq : ‖z.2.q‖ < 1 := lt_of_lt_of_le hz'.2.2.1 hR3
    have hpv : ‖z.2.p‖ < 1 := lt_of_lt_of_le hz'.2.2.2 hR1
    have hqSq : ‖z.2.q‖ ^ 2 < 1 := by
      nlinarith [mul_nonneg (norm_nonneg z.2.q)
        (show 0 ≤ 1 - ‖z.2.q‖ by linarith)]
    have hpSq : ‖z.2.p‖ ^ 2 < 1 := by
      nlinarith [mul_nonneg (norm_nonneg z.2.p)
        (show 0 ≤ 1 - ‖z.2.p‖ by linarith)]
    have hphaseSum : ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 < 4 := by nlinarith
    have hphase : ‖z.2‖ < 2 := by
      rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [← Real.sqrt_eq_rpow]
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (calc
          Real.sqrt (‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2) < Real.sqrt 4 :=
            Real.sqrt_lt_sqrt (by positivity) hphaseSum
          _ = 2 := by norm_num)
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, Prod.norm_def]
    exact max_lt_iff.mpr ⟨htt.trans (by norm_num), hphase.trans (by norm_num)⟩
  have hQRvol : volume QR < ⊤ := lt_of_le_of_lt
    (measure_mono hQRball) measure_ball_lt_top
  set_option linter.style.haveILetI false in
  letI truncatedPowerCylinderFinite : IsFiniteMeasure (volume.restrict QR) :=
    (isFiniteMeasure_restrict).2 hQRvol.ne
  rcases hfH with ⟨G, hfLp, hGLp, hweak⟩
  let β : ℝ → ℝ := fun x => truncatedPowerBeta a p M (x + a)
  have hβsmooth : ContDiff ℝ 2 β :=
    truncatedPowerShift_contDiff (a := a) (p := p) (M := M) ha
  have hβ1 : ContDiff ℝ 1 β := hβsmooth.of_le (by norm_num)
  obtain ⟨C, C₂, hC, _hC₂, hCb, _hC₂b⟩ :=
    truncatedPowerBeta_derivative_bounds (a := a) (p := p) (M := M) ha hM
  have hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C := by
    refine ⟨C, hC, ?_⟩
    intro x
    rw [show deriv β x = deriv (truncatedPowerBeta a p M) (x + a) from
      truncatedPowerShift_deriv (a := a) (p := p) (M := M) ha]
    exact hCb (x + a)
  have hβb' := hβb
  obtain ⟨C₁, hC₁, hC₁x⟩ := hβb
  let q : ℝ → ℝ := fun x => β x - β 0
  have hq : ContDiff ℝ 1 q := hβ1.sub contDiff_const
  have hq0 : q 0 = 0 := by simp [q]
  have hqderiv (x : ℝ) : deriv q x = deriv β x := by simp [q]
  have hqderivBound (x : ℝ) : ‖deriv q x‖₊ ≤ C₁.toNNReal := by
    rw [hqderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal C₁ hC₁]
    exact hC₁x x
  have hqLip : LipschitzWith C₁.toNNReal q :=
    lipschitzWith_of_nnNorm_deriv_le (hq.differentiable one_ne_zero) hqderivBound
  have hvalue : MemLp (fun z => β (f z)) 2 (volume.restrict QR) := by
    have hcomp : MemLp (fun z => q (f z)) 2 (volume.restrict QR) :=
      hqLip.comp_memLp hq0 hfLp
    have hconst : MemLp (fun _ : ℝ × GKEK.Phase d => β 0) 2
        (volume.restrict QR) := memLp_const _
    have hsum := hcomp.add hconst
    convert hsum using 1
    ext z
    simp [q]
  have hgradMeas : AEStronglyMeasurable
      (fun z => deriv β (f z) • G z) (volume.restrict QR) := by
    have hderiv : AEStronglyMeasurable (fun z => deriv β (f z))
        (volume.restrict QR) :=
      (hβ1.continuous_deriv le_rfl).comp_aestronglyMeasurable
        hfLp.aestronglyMeasurable
    exact hderiv.smul hGLp.aestronglyMeasurable
  have hgrad : MemLp (fun z => deriv β (f z) • G z) 2
      (volume.restrict QR) := by
    refine hGLp.of_le_mul (c := C₁) hgradMeas ?_
    filter_upwards with z
    calc
      ‖deriv β (f z) • G z‖ = |deriv β (f z)| * ‖G z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ C₁ * ‖G z‖ := mul_le_mul_of_nonneg_right (hC₁x _) (norm_nonneg _)
  have hUopen := truncatedPowerOpenCylinder_isOpen (d := d) R hR
  have hweakβ := GKEK.Internal.Regularity.smoothConvexWeakMomentumGradient
    hUopen hweak hβsmooth hβb'
  change GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0)
    (fun z => β (f z))
  exact ⟨fun z => deriv β (f z) • G z, hvalue, hgrad, hweakβ⟩

/-- **The truncated powers step in the proof of the local upper bound for kinetic subsolutions**.
Fixes one truncated-power family above `L + κ`, proves the scalar approximation and source bounds,
and carries the renormalization through both weak solution structures. -/
theorem truncatedPowerRenormalization {d : ℕ} (lam Λ R p κ : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1) (hp : 1 ≤ p) (hκ : 0 < κ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hfH : GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f)
    (hf : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)) A B S f)
    (hfNonneg : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) :
    let QR : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)
    let U : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)
    let L : ℝ := (eLpNorm S ⊤ (volume.restrict QR)).toReal
    let a : ℝ := L + κ
    let u : ℝ × GKEK.Phase d → ℝ := fun z => f z + a
    ∃ β : ℝ → ℝ → ℝ,
      (∀ M : ℝ, a < M → ContDiff ℝ 2 (β M) ∧
        ConvexOn ℝ Set.univ (β M) ∧ Monotone (β M) ∧
        (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          (∀ x, |deriv (β M) x| ≤ C₁) ∧
          (∀ x, |deriv (deriv (β M)) x| ≤ C₂)) ∧
        (∀ x, a ≤ x → 0 ≤ β M x ∧ β M x ≤ x ^ p)) ∧
      (∀ M₁ M₂ : ℝ, a < M₁ → M₁ ≤ M₂ → ∀ x, a ≤ x → β M₁ x ≤ β M₂ x) ∧
      (∀ x, a ≤ x → Tendsto (fun M => β M x) atTop (nhds (x ^ p))) ∧
      ∀ M : ℝ, a < M →
        (∀ᵐ z ∂volume.restrict QR,
          0 ≤ β M (u z) ∧ β M (u z) ≤ (u z) ^ p ∧
            |deriv (β M) (u z) * S z| ≤ p * (u z) ^ p) ∧
        GKEK.IsWeakSubsolution U A B
          (fun z => deriv (β M) (u z) * S z) (fun z => β M (u z)) ∧
        GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0)
          (fun z => β M (u z)) := by
  dsimp only
  let QR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)
  let L : ℝ := (eLpNorm S ⊤ (volume.restrict QR)).toReal
  let a : ℝ := L + κ
  let u : ℝ × GKEK.Phase d → ℝ := fun z => f z + a
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have haEq : a = L + κ := rfl
  have hSbounded : GKEK.EssentiallyBoundedOn volume Set.univ S := by
    rcases hcoef with ⟨_, _, _, _, _, _, hSbounded⟩
    exact hSbounded
  have hcoefRenorm := hcoef
  have hSQR := truncatedPowerSourceNormBound QR S hSbounded
  let β : ℝ → ℝ → ℝ := fun M x => truncatedPowerBeta a p M x
  have hscalar : ∀ M, a < M → ContDiff ℝ 2 (β M) ∧
      ConvexOn ℝ Set.univ (β M) ∧ Monotone (β M) ∧
      (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ x, |deriv (β M) x| ≤ C₁) ∧
        (∀ x, |deriv (deriv (β M)) x| ≤ C₂)) ∧
      (∀ x, a ≤ x → 0 ≤ β M x ∧ β M x ≤ x ^ p) := by
    intro M hM
    have hC := truncatedPowerBeta_derivative_bounds
      (a := a) (p := p) (M := M) ha hM
    refine ⟨truncatedPowerBeta_contDiff ha, truncatedPowerBeta_convex ha hp,
      truncatedPowerBeta_monotone ha hp, hC, ?_⟩
    intro x hax
    constructor
    · exact truncatedPowerBeta_nonneg (M := M) ha hp hax
    · have hle := truncatedPowerBeta_le_power (M := M) ha hp hax
      simpa [Real.rpow_eq_pow] using hle
  have hmono : ∀ M₁ M₂, a < M₁ → M₁ ≤ M₂ → ∀ x, a ≤ x →
      β M₁ x ≤ β M₂ x := by
    intro M₁ M₂ hM₁ hM x hax
    exact truncatedPowerBeta_mono_M ha hp hM₁ hM hax
  have hlimit : ∀ x, a ≤ x →
      Tendsto (fun M => β M x) atTop (nhds (x ^ p)) := by
    intro x hax
    simpa [Real.rpow_eq_pow] using truncatedPowerBeta_tendsto_power ha hp hax
  refine ⟨β, hscalar, hmono, hlimit, ?_⟩
  intro M hM
  have hUopen := truncatedPowerOpenCylinder_isOpen (d := d) R hR
  have hnewWeak := truncatedPowerRenormalizedWeakSubsolution
    U hUopen lam Λ a p ha hp M A B S f hcoefRenorm hf hM
  have hnewH := truncatedPowerComposedCylinderH
    (d := d) hR hR1 f a p M ha hp hM hfH
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hfNonneg, hSQR] with z hfn hsz
    have hx : a ≤ u z := by
      dsimp [u]
      linarith [hL, hκ, haEq]
    have hpoint := truncatedPowerSourcePointwiseBound
      hL hκ hp hM (u z) (S z) hx haEq hsz
    simpa [β, u] using hpoint
  · simpa [β, u] using hnewWeak
  · simpa [β, u] using hnewH

end GKEK.Internal.Regularity
