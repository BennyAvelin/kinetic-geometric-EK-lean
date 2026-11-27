/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A smooth logarithmic extension -/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace GKEK.Internal.Wells

private def poissonLogExtensionProfile (δ r : ℝ) : ℝ :=
  Real.smoothTransition ((r + δ / 2) / (δ / 4))

private def poissonLogExtensionBase (δ r : ℝ) : ℝ :=
  δ + poissonLogExtensionProfile δ r * r

private def poissonLogExtensionFunction (δ : ℝ) : ℝ → ℝ :=
  fun r => Real.log (poissonLogExtensionBase δ r)

private theorem poissonLogExtensionProfileBounds (δ r : ℝ) :
    0 ≤ poissonLogExtensionProfile δ r ∧ poissonLogExtensionProfile δ r ≤ 1 := by
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem poissonLogExtensionProfileZero {δ r : ℝ} (hδ : 0 < δ)
    (hr : r ≤ -δ / 2) : poissonLogExtensionProfile δ r = 0 := by
  unfold poissonLogExtensionProfile
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · positivity

private theorem poissonLogExtensionProfileOne {δ r : ℝ} (hδ : 0 < δ)
    (hr : -δ / 4 ≤ r) : poissonLogExtensionProfile δ r = 1 := by
  unfold poissonLogExtensionProfile
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity)).2
  nlinarith

private theorem poissonLogExtensionBasePos {δ r : ℝ} (hδ : 0 < δ) :
    0 < poissonLogExtensionBase δ r := by
  by_cases hleft : r ≤ -δ / 2
  · unfold poissonLogExtensionBase
    rw [poissonLogExtensionProfileZero hδ hleft]
    simpa using hδ
  · by_cases hnonneg : 0 ≤ r
    · have hterm : 0 ≤ poissonLogExtensionProfile δ r * r :=
        mul_nonneg (poissonLogExtensionProfileBounds δ r).1 hnonneg
      unfold poissonLogExtensionBase
      linarith
    · have hrneg : r < 0 := lt_of_not_ge hnonneg
      have hproduct : r ≤ poissonLogExtensionProfile δ r * r := by
        calc
          r = 1 * r := by ring
          _ ≤ poissonLogExtensionProfile δ r * r :=
            mul_le_mul_of_nonpos_right (poissonLogExtensionProfileBounds δ r).2 hrneg.le
      have hsum : 0 < δ + r := by
        have : -δ / 2 < r := lt_of_not_ge hleft
        linarith
      unfold poissonLogExtensionBase
      linarith

private theorem poissonLogExtensionBaseContDiff (δ : ℝ) :
    ContDiff ℝ ∞ (poissonLogExtensionBase δ) := by
  unfold poissonLogExtensionBase poissonLogExtensionProfile
  fun_prop

private theorem poissonLogExtensionFunctionContDiff {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (poissonLogExtensionFunction δ) := by
  have hlog := (poissonLogExtensionBaseContDiff δ).log
    (fun r => (poissonLogExtensionBasePos (δ := δ) (r := r) hδ).ne')
  exact hlog.of_le (by norm_num)

private def poissonLogExtensionShiftedLog (δ : ℝ) : ℝ → ℝ :=
  fun r => Real.log (r + δ)

private theorem poissonLogExtensionShiftedLogDeriv (δ r : ℝ) :
    deriv (poissonLogExtensionShiftedLog δ) r = (r + δ)⁻¹ := by
  change deriv (fun s : ℝ => Real.log (s + δ)) r = _
  rw [deriv_comp_add_const]
  exact Real.deriv_log (r + δ)

private theorem poissonLogExtensionShiftedLogSecondDeriv (δ r : ℝ) :
    deriv (deriv (poissonLogExtensionShiftedLog δ)) r = -((r + δ)⁻¹) ^ 2 := by
  rw [show deriv (poissonLogExtensionShiftedLog δ) = fun s => (s + δ)⁻¹ by
    funext s
    exact poissonLogExtensionShiftedLogDeriv δ s]
  rw [deriv_comp_add_const, deriv_inv, inv_pow]

private theorem poissonLogExtensionRightEventuallyEq {δ r : ℝ}
    (hδ : 0 < δ) (hr : -δ / 4 < r) :
    poissonLogExtensionFunction δ =ᶠ[𝓝 r] poissonLogExtensionShiftedLog δ := by
  filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
  have hprofile : poissonLogExtensionProfile δ s = 1 :=
    poissonLogExtensionProfileOne hδ (le_of_lt hs)
  simp [poissonLogExtensionFunction, poissonLogExtensionBase,
    poissonLogExtensionShiftedLog, hprofile]
  congr 1
  ring

private theorem poissonLogExtensionLeftEventuallyEq {δ r : ℝ}
    (hδ : 0 < δ) (hr : r < -δ / 2) :
    poissonLogExtensionFunction δ =ᶠ[𝓝 r] (fun _ : ℝ => Real.log δ) := by
  filter_upwards [isOpen_Iio.mem_nhds hr] with s hs
  have hprofile : poissonLogExtensionProfile δ s = 0 :=
    poissonLogExtensionProfileZero hδ (le_of_lt hs)
  simp [poissonLogExtensionFunction, poissonLogExtensionBase, hprofile]

/-- **A step in the proof of equation (eq:poisson-log-equation)**. For every positive regularization
parameter, the logarithm on the nonnegative ray has a twice continuously differentiable extension to
the whole line whose first derivative is bounded. -/
theorem exists_regularized_log_extension (δ : ℝ) (hδ : 0 < δ) :
    ∃ β : ℝ → ℝ, ContDiff ℝ 2 β ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |deriv β r| ≤ C) ∧
      ∀ r : ℝ, 0 ≤ r →
        β r = Real.log (r + δ) ∧
          deriv β r = (r + δ)⁻¹ ∧
            deriv (deriv β) r = -((r + δ)⁻¹) ^ 2 := by
  let β := poissonLogExtensionFunction δ
  have hβ : ContDiff ℝ 2 β := by
    exact poissonLogExtensionFunctionContDiff hδ
  have hderivContinuous : Continuous (deriv β) :=
    hβ.continuous_deriv (by norm_num)
  let K : Set ℝ := Set.Icc (-δ / 2) (-δ / 4)
  have hKcompact : IsCompact K := by
    exact isCompact_Icc
  have hKnonempty : K.Nonempty := by
    refine ⟨-δ / 2, ?_⟩
    constructor
    · rfl
    · linarith
  have habsContinuous : Continuous (fun r : ℝ => |deriv β r|) :=
    continuous_abs.comp hderivContinuous
  have hmiddleBounded : BddAbove ((fun r : ℝ => |deriv β r|) '' K) :=
    hKcompact.bddAbove_image habsContinuous.continuousOn
  have hmiddleNonneg : 0 ≤ sSup ((fun r : ℝ => |deriv β r|) '' K) := by
    obtain ⟨r, hr⟩ := hKnonempty
    have hmem : |deriv β r| ∈ (fun s : ℝ => |deriv β s|) '' K :=
      ⟨r, hr, rfl⟩
    exact (abs_nonneg _).trans (le_csSup hmiddleBounded hmem)
  let C := max (4 / (3 * δ)) (sSup ((fun r : ℝ => |deriv β r|) '' K))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact le_max_of_le_left (by positivity)
  refine ⟨β, hβ, ⟨C, hC, ?_⟩, ?_⟩
  · intro r
    by_cases hleft : r < -δ / 2
    · have hlocal := poissonLogExtensionLeftEventuallyEq hδ hleft
      have hzero : deriv β r = 0 := by
        have heq := hlocal.deriv_eq
        simpa [β] using heq
      rw [hzero, abs_zero]
      exact hC
    · by_cases hright : -δ / 4 < r
      · have hlocal := poissonLogExtensionRightEventuallyEq hδ hright
        have hderiv : deriv β r = (r + δ)⁻¹ := by
          have heq := hlocal.deriv_eq
          rw [poissonLogExtensionShiftedLogDeriv] at heq
          exact heq
        have hden : 0 < r + δ := by linarith
        have hdenLower : 3 * δ / 4 ≤ r + δ := by linarith
        have hinvBound : (r + δ)⁻¹ ≤ 4 / (3 * δ) := by
          calc
            (r + δ)⁻¹ = 1 / (r + δ) := by simp
            _ ≤ 1 / (3 * δ / 4) := one_div_le_one_div_of_le (by positivity) hdenLower
            _ = 4 / (3 * δ) := by field_simp
        rw [hderiv, abs_of_pos (inv_pos.mpr hden)]
        exact hinvBound.trans (le_max_left _ _)
      · have hrleft : -δ / 2 ≤ r := le_of_not_gt hleft
        have hrright : r ≤ -δ / 4 := le_of_not_gt hright
        have hrK : r ∈ K := ⟨hrleft, hrright⟩
        have hmem : |deriv β r| ∈ (fun s : ℝ => |deriv β s|) '' K :=
          ⟨r, hrK, rfl⟩
        have hbound := le_csSup hmiddleBounded hmem
        exact hbound.trans (le_max_right _ _)
  · intro r hr
    have hprofile : poissonLogExtensionProfile δ r = 1 :=
      poissonLogExtensionProfileOne hδ (by linarith)
    have hbase : poissonLogExtensionBase δ r = r + δ := by
      unfold poissonLogExtensionBase
      rw [hprofile]
      ring
    have hvalue : β r = Real.log (r + δ) := by
      change poissonLogExtensionFunction δ r = Real.log (r + δ)
      rw [poissonLogExtensionFunction, hbase]
    have hr' : -δ / 4 < r := by nlinarith [hδ, hr]
    have hlocal := poissonLogExtensionRightEventuallyEq hδ hr'
    have hfirst : deriv β r = (r + δ)⁻¹ := by
      have heq := hlocal.deriv_eq
      rw [poissonLogExtensionShiftedLogDeriv] at heq
      exact heq
    have hsecond : deriv (deriv β) r = -((r + δ)⁻¹) ^ 2 := by
      have heq := hlocal.deriv.deriv_eq
      rw [poissonLogExtensionShiftedLogSecondDeriv] at heq
      exact heq
    exact ⟨hvalue, hfirst, hsecond⟩

end GKEK.Internal.Wells

end
