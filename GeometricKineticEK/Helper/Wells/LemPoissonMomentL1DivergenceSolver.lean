/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcPropBounded
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.Order.Filter.IsBounded

/-!
# Bounded divergence solver for the local Poisson moment estimate
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem poissonMomentL1TopNormBound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f (⊤ : ℝ≥0∞) μ)
    (hμ : μ ≠ 0) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ 2) :
    (eLpNorm f (⊤ : ℝ≥0∞) μ).toReal ≤ 2 := by
  letI instPoissonMomentL1AENeBot : NeBot (ae μ) := ae_neBot.mpr hμ
  rw [MeasureTheory.toReal_eLpNorm, MeasureTheory.lpNorm_exponent_top_eq_essSup hf]
  exact essSup_le_of_ae_le 2 hbound
    (isCoboundedUnder_le_of_le (ae μ) fun _ => norm_nonneg _)

set_option linter.unusedVariables false in
/-- A bounded mean-zero datum on a cube admits the fixed-profile Bogovskii field and its zero-trace
gradient bounds. The divergence solver step in the proof of Lemma (lem:poisson-moment-l1), sourced.
-/
theorem poisson_moment_l1_divergence_solver {d : ℕ} (hd : 0 < d)
    (θ : GKEK.Pos d → ℝ) (hθsmooth : ContDiff ℝ ∞ θ) (hθcompact : HasCompactSupport θ)
    (hθsupport : tsupport θ ⊆ Metric.ball 0 1) (hθunit : ∫ q, θ q ∂volume = 1) :
    let ψ := GKEK.Internal.Wells.bogovskiiUnitProfile θ
    let A := GKEK.Internal.Wells.bogovskiiA ψ
    let C₂ := GKEK.Internal.Wells.bogovskiiC2 ψ
    ∀ (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Qq : Set (GKEK.Pos d))
      (hQ : Qq = {q | ∀ i : Fin d, |q i - c i| < ℓ / 2}),
      ∀ h : GKEK.Pos d → ℝ, MemLp h (⊤ : ℝ≥0∞) (volume.restrict Qq) →
      (∫ q in Qq, h q ∂volume = 0) →
      (∀ᵐ q ∂(volume.restrict Qq), |h q| ≤ 2) →
      ∃ W : GKEK.Pos d → GKEK.Pos d, ∃ DW : Fin d → Fin d → GKEK.Pos d → ℝ,
        GKEK.Internal.Wells.HasH01Closure Qq W DW ∧
        MemLp W (⊤ : ℝ≥0∞) (volume.restrict Qq) ∧
        (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          -∫ q, inner ℝ (W q) (gradient φ q) ∂volume =
            ∫ q in Qq, h q * φ q ∂volume) ∧
        (∀ q ∉ closure Qq, W q = 0) ∧
        (eLpNorm (fun q => ‖W q‖) (⊤ : ℝ≥0∞) (volume.restrict Qq)).toReal +
          (eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2))
            2 (volume.restrict Qq)).toReal ≤
            (A * ℓ + C₂ * ℓ ^ ((d : ℝ) / 2)) *
              (eLpNorm h (⊤ : ℝ≥0∞) (volume.restrict Qq)).toReal ∧
        (A * ℓ + C₂ * ℓ ^ ((d : ℝ) / 2)) *
          (eLpNorm h (⊤ : ℝ≥0∞) (volume.restrict Qq)).toReal ≤
          2 * (A * ℓ + C₂ * ℓ ^ ((d : ℝ) / 2)) := by
  classical
  dsimp only
  intro c ℓ hℓ Qq hQ h hh hmean hbound
  subst Qq
  let Q : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - c i| < ℓ / 2}
  have hQopen : IsOpen Q := by
    have hcoord (i : Fin d) : Continuous (fun q : GKEK.Pos d => q i) := by
      change Continuous (fun q : PiLp 2 (fun _ : Fin d => ℝ) => q.ofLp i)
      exact PiLp.continuous_apply 2 _ i
    have hi (i : Fin d) : IsOpen {q : GKEK.Pos d | |q i - c i| < ℓ / 2} :=
      isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
    have hset : Q = ⋂ i : Fin d, {q : GKEK.Pos d | |q i - c i| < ℓ / 2} := by
      ext q
      simp [Q]
    rw [hset]
    exact isOpen_iInter_of_finite hi
  have hc : c ∈ Q := by
    simp only [Q, Set.mem_ofPred_eq]
    intro i
    simp only [sub_self, abs_zero]
    linarith
  have hμne : volume.restrict Q ≠ 0 := by
    intro hzero
    have hmeasure : volume Q = 0 := by
      have h := congrArg (fun μ : Measure (GKEK.Pos d) => μ Set.univ) hzero
      simpa using h
    exact (ne_of_gt (hQopen.measure_pos volume ⟨c, hc⟩)) hmeasure
  have htop : (eLpNorm h (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal ≤ 2 :=
    poissonMomentL1TopNormBound hh hμne (by simpa [Real.norm_eq_abs] using hbound)
  have hbc := bc_bounded_divergence_test (n := d) (Nat.succ_le_iff.mpr hd)
    θ hθsmooth hθcompact hθsupport hθunit
  dsimp only at hbc
  obtain ⟨hsolve, _⟩ := hbc c ℓ hℓ
  obtain ⟨W, DW, hclosure, hweak, houtside, hWmem, hestimate⟩ := hsolve h hh hmean
  refine ⟨W, DW, hclosure, hWmem, hweak, houtside, ?_, ?_⟩
  · exact hestimate
  · have hA : 0 ≤ GKEK.Internal.Wells.bogovskiiA
        (GKEK.Internal.Wells.bogovskiiUnitProfile θ) := by
      dsimp [GKEK.Internal.Wells.bogovskiiA, GKEK.Internal.Wells.bogovskiiUnitProfile]
      apply mul_nonneg
      · apply mul_nonneg
        · exact ENNReal.toReal_nonneg
        · exact Real.rpow_nonneg (by positivity) _
      · apply Real.sSup_nonneg
        intro x hx
        rcases hx with ⟨y, rfl⟩
        exact abs_nonneg _
    have hC₂ : 0 ≤ GKEK.Internal.Wells.bogovskiiC2
        (GKEK.Internal.Wells.bogovskiiUnitProfile θ) := Real.sqrt_nonneg _
    have hcoeff : 0 ≤
        GKEK.Internal.Wells.bogovskiiA
            (GKEK.Internal.Wells.bogovskiiUnitProfile θ) * ℓ +
          GKEK.Internal.Wells.bogovskiiC2
            (GKEK.Internal.Wells.bogovskiiUnitProfile θ) * ℓ ^ ((d : ℝ) / 2) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left htop hcoeff
    calc
      _ ≤ _ := hmul
      _ = _ := by ring

end GKEK.Internal.Wells
