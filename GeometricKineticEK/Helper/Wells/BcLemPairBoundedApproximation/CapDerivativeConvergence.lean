/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Derivative convergence under a bounded smooth composition

The derivative-column estimate used in the bounded approximation step in the proof of the extension
of the moment pairing to bounded H₀¹ tests. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace GKEK.Internal.Wells

/-- If the derivative columns of `V n` converge in `L²`, then composition with `P` preserves that
convergence when the limiting derivative of `P` is `a • id`. This is the cap derivative step for the
bounded approximation step in the proof of the extension of the moment pairing to bounded H₀¹ tests,
sourced. -/
theorem bc_tendsto_eLpNorm_derivative_column_comp {d : ℕ}
    (P : GKEK.Pos d → GKEK.Pos d) (hP : ContDiff ℝ 1 P)
    (V : ℕ → GKEK.Pos d → GKEK.Pos d) (hV : ∀ n, ContDiff ℝ 1 (V n))
    (U D : GKEK.Pos d → GKEK.Pos d) (v : GKEK.Pos d) (a : ℝ) (C : ℝ≥0)
    (hC : ∀ z, ‖fderiv ℝ P z‖ ≤ C)
    (hP_at : ∀ᵐ x ∂volume,
      fderiv ℝ P (U x) = a • ContinuousLinearMap.id ℝ (GKEK.Pos d))
    (hV_ae : ∀ᵐ x ∂volume, Tendsto (fun n => V n x) atTop (𝓝 (U x)))
    (hD : MemLp D 2 volume)
    (hconv : Tendsto
      (fun n => eLpNorm (fun x => fderiv ℝ (V n) x v - D x) 2 volume)
      atTop (𝓝 0)) :
    Tendsto
      (fun n => eLpNorm (fun x => fderiv ℝ (P ∘ V n) x v - a • D x) 2 volume)
      atTop (𝓝 0) := by
  let δ : ℕ → GKEK.Pos d → GKEK.Pos d := fun n x =>
    fderiv ℝ (V n) x v - D x
  let A : ℕ → GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun n x w =>
    fderiv ℝ P (V n x) w
  let first : ℕ → GKEK.Pos d → GKEK.Pos d := fun n x => A n x (δ n x)
  let second : ℕ → GKEK.Pos d → GKEK.Pos d := fun n x =>
    A n x (D x) - a • D x
  have hfdP : Continuous (fun z => fderiv ℝ P z) :=
    hP.continuous_fderiv (by norm_num)
  have hAcont (n : ℕ) : Continuous (fun x => fderiv ℝ P (V n x)) :=
    hfdP.comp (hV n).continuous
  have hDeltacont (n : ℕ) :
      Continuous (fun x => fderiv ℝ (V n) x v) :=
    ((hV n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDeltaMeas (n : ℕ) : AEStronglyMeasurable (δ n) volume := by
    exact (hDeltacont n).aestronglyMeasurable.sub hD.aestronglyMeasurable
  have hfirstMeas (n : ℕ) : AEStronglyMeasurable (first n) volume := by
    simpa only [ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ (GKEK.Pos d)).aestronglyMeasurable_comp₂
        (hDeltaMeas n) (hAcont n).aestronglyMeasurable
  have hfirst_bound (n : ℕ) :
      eLpNorm (first n) 2 volume ≤ C • eLpNorm (δ n) 2 volume := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hfirstMeas n)
      (Filter.Eventually.of_forall fun x => ?_) 2
    have hnorm := (ContinuousLinearMap.le_opNorm
      (fderiv ℝ P (V n x)) (δ n x)).trans
        (mul_le_mul_of_nonneg_right (hC (V n x)) (norm_nonneg (δ n x)))
    exact_mod_cast hnorm
  have hfixed_meas (n : ℕ) :
      AEStronglyMeasurable (fun x => A n x (D x)) volume :=
    (ContinuousLinearMap.apply ℝ (GKEK.Pos d)).aestronglyMeasurable_comp₂
      hD.aestronglyMeasurable (hAcont n).aestronglyMeasurable
  have hfixed_limit :
      ∀ᵐ x ∂volume,
        Tendsto (fun n => A n x (D x)) atTop (𝓝 (a • D x)) := by
    filter_upwards [hV_ae, hP_at] with x hxV hxP
    have hcont : Continuous (fun z : GKEK.Pos d => fderiv ℝ P z (D x)) :=
      hfdP.clm_apply continuous_const
    have hpoint :
        Tendsto (fun n => fderiv ℝ P (V n x) (D x)) atTop
          (𝓝 (fderiv ℝ P (U x) (D x))) := by
      convert (hcont.tendsto (U x)).comp hxV using 1
      rfl
    have hvalue : fderiv ℝ P (U x) (D x) = a • D x := by
      rw [hxP]
      simp
    simpa only [A, hvalue] using hpoint
  have hfixed_bound (n : ℕ) :
      ∀ᵐ x ∂volume,
        ‖A n x (D x) - a • D x‖ₑ ≤ (2 * C : ℝ≥0) * ‖D x‖ₑ := by
    filter_upwards [hP_at] with x hxP
    have hvalue : fderiv ℝ P (U x) (D x) = a • D x := by
      rw [hxP]
      simp
    have hleft : ‖A n x (D x)‖ ≤ (C : ℝ) * ‖D x‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ P (V n x)) (D x)).trans
        (mul_le_mul_of_nonneg_right (hC (V n x)) (norm_nonneg _))
    have hright : ‖a • D x‖ ≤ (C : ℝ) * ‖D x‖ := by
      rw [← hvalue]
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ P (U x)) (D x)).trans
        (mul_le_mul_of_nonneg_right (hC (U x)) (norm_nonneg _))
    have hreal :
        ‖A n x (D x) - a • D x‖ ≤ (2 : ℝ) * (C : ℝ) * ‖D x‖ := by
      calc
        ‖A n x (D x) - a • D x‖ ≤ ‖A n x (D x)‖ + ‖a • D x‖ := norm_sub_le _ _
        _ ≤ (C : ℝ) * ‖D x‖ + (C : ℝ) * ‖D x‖ := add_le_add hleft hright
        _ = (2 : ℝ) * (C : ℝ) * ‖D x‖ := by ring
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
    exact_mod_cast hreal
  have hsecond_tendsto :
      Tendsto (fun n => eLpNorm (second n) 2 volume) atTop (𝓝 0) := by
    have h := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto
        (m := volume) (l := atTop) (q := (2 : ℝ≥0∞))
        (by norm_num)
        (Filter.Eventually.of_forall hfixed_meas)
        hD
        (C := 2 * C)
        (Filter.Eventually.of_forall hfixed_bound)
        hfixed_limit
    change Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ P (V n x) (D x)) - (fun x => a • D x)) 2 volume)
      atTop (𝓝 0)
    exact h
  have hscale :
      Tendsto (fun n => C • eLpNorm (δ n) 2 volume) atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun n => (C : ℝ≥0∞) * eLpNorm
          (fun x => fderiv ℝ (V n) x v - D x) 2 volume) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (ENNReal.Tendsto.const_mul hconv
          (Or.inr (by simp : (C : ℝ≥0∞) ≠ ∞)))
    simpa [ENNReal.smul_def, δ] using hmul
  have hfirst_tendsto :
      Tendsto (fun n => eLpNorm (first n) 2 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
      (fun _ => by positivity) hfirst_bound
  have hchain (n : ℕ) (x : GKEK.Pos d) :
      fderiv ℝ (P ∘ V n) x v = fderiv ℝ P (V n x) (fderiv ℝ (V n) x v) := by
    rw [fderiv_comp x (hP.differentiable_one.differentiableAt)
      ((hV n).differentiable_one.differentiableAt)]
    rfl
  have hdecomp (n : ℕ) (x : GKEK.Pos d) :
      fderiv ℝ (P ∘ V n) x v - a • D x = first n x + second n x := by
    rw [hchain]
    simp only [first, second, A, δ, ContinuousLinearMap.map_sub]
    abel
  have hsum :
      Tendsto (fun n => eLpNorm (first n) 2 volume + eLpNorm (second n) 2 volume)
        atTop (𝓝 0) := by
    simpa using hfirst_tendsto.add hsecond_tendsto
  have herror_bound (n : ℕ) :
      eLpNorm (fun x => fderiv ℝ (P ∘ V n) x v - a • D x) 2 volume ≤
        eLpNorm (first n) 2 volume + eLpNorm (second n) 2 volume := by
    calc
      _ = eLpNorm (first n + second n) 2 volume := by
        congr 1
        funext x
        exact hdecomp n x
      _ ≤ eLpNorm (first n) 2 volume + eLpNorm (second n) 2 volume :=
        eLpNorm_add_le (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => by positivity) herror_bound

end GKEK.Internal.Wells
