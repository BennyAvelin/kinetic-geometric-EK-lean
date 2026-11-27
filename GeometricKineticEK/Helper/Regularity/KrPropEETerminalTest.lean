/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrLemSmooth

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Terminal energy test

The terminal test step in the proof of the kinetic energy estimate. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal Topology Laplacian

namespace GKEK.Internal.Regularity

local instance instEETerminalTestDecidableProp (p : Prop) : Decidable p :=
  Classical.propDecidable p

private noncomputable def eeTerminalRadialCutoff {d : ℕ} (a b : ℝ)
    (x : GKEK.Pos d) : ℝ :=
  Real.smoothTransition ((b - ‖x‖) / (b - a))

private theorem eeTerminalSmoothTransitionDerivativeBound :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, ‖deriv Real.smoothTransition x‖ ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    Real.smoothTransition.contDiff.continuous_deriv (n := ∞) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 1, by positivity, ?_⟩
  intro x
  by_cases hleft : x < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [eventually_lt_nhds hleft] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    have hd := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    have hz : deriv Real.smoothTransition x = 0 := by simpa using hd.deriv
    simp [hz]
  · by_cases hright : 1 < x
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => (1 : ℝ)) := by
        filter_upwards [eventually_gt_nhds hright] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      have hd := (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
      have hz : deriv Real.smoothTransition x = 0 := by simpa using hd.deriv
      simp [hz]
    · have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
      exact (hM₀ x hx).trans (le_max_left _ _)

private theorem eeTerminalSmoothTransitionLipschitz :
    ∃ M : ℝ, 0 < M ∧
      LipschitzWith (Real.toNNReal M) Real.smoothTransition := by
  obtain ⟨M, hM, hbound⟩ := eeTerminalSmoothTransitionDerivativeBound
  have hfd : ∀ x : ℝ,
      ‖fderiv ℝ Real.smoothTransition x‖₊ ≤ Real.toNNReal M := by
    intro x
    have hreal : ‖fderiv ℝ Real.smoothTransition x‖ ≤ M := by
      simpa [norm_deriv_eq_norm_fderiv] using hbound x
    apply NNReal.coe_le_coe.mp
    rw [Real.toNNReal_of_nonneg hM.le]
    exact hreal
  have hdiff : Differentiable ℝ Real.smoothTransition := by
    have h := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
    exact h.differentiable (by simp)
  exact ⟨M, hM, lipschitzWith_of_nnNorm_fderiv_le hdiff hfd⟩

private theorem eeTerminalRadialCutoffSmooth {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (eeTerminalRadialCutoff (d := d) a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hev : eeTerminalRadialCutoff (d := d) a b =ᶠ[𝓝 (0 : GKEK.Pos d)]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds 0 ha] with y hy
      rw [eeTerminalRadialCutoff, Real.smoothTransition.one_of_one_le]
      apply (one_le_div (sub_pos.mpr hab)).2
      rw [mem_ball_zero_iff] at hy
      linarith
    exact (contDiffAt_const).congr_of_eventuallyEq hev
  · have hnorm : ContDiffAt ℝ ∞ (fun y : GKEK.Pos d => ‖y‖) x :=
      contDiffAt_norm ℝ hx
    have harg : ContDiffAt ℝ ∞
        (fun y : GKEK.Pos d => (b - ‖y‖) / (b - a)) x := by
      exact (contDiffAt_const.sub hnorm).div_const _
    exact Real.smoothTransition.contDiff.contDiffAt.comp x harg

private theorem eeTerminalRadialCutoffRange {d : ℕ} {a b : ℝ} (x : GKEK.Pos d) :
    0 ≤ eeTerminalRadialCutoff (d := d) a b x ∧
      eeTerminalRadialCutoff (d := d) a b x ≤ 1 := by
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem eeTerminalRadialCutoffEqOne {d : ℕ} {a b : ℝ}
    (hab : a < b) {x : GKEK.Pos d} (hx : ‖x‖ ≤ a) :
    eeTerminalRadialCutoff (d := d) a b x = 1 := by
  rw [eeTerminalRadialCutoff, Real.smoothTransition.one_of_one_le]
  apply (one_le_div (sub_pos.mpr hab)).2
  linarith

private theorem eeTerminalRadialCutoffZero {d : ℕ} {a b : ℝ}
    (hab : a < b) {x : GKEK.Pos d} (hx : b ≤ ‖x‖) :
    eeTerminalRadialCutoff (d := d) a b x = 0 := by
  rw [eeTerminalRadialCutoff, Real.smoothTransition.zero_of_nonpos]
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · exact le_of_lt (sub_pos.mpr hab)

private theorem eeTerminalRadialCutoffLipschitz {d : ℕ} {a b M : ℝ}
    (hab : a < b) (hM : LipschitzWith (Real.toNNReal M) Real.smoothTransition) :
    LipschitzWith (Real.toNNReal M * Real.toNNReal (b - a)⁻¹)
      (eeTerminalRadialCutoff (d := d) a b) := by
  have harg : LipschitzWith (Real.toNNReal (b - a)⁻¹)
      (fun x : ℝ => (b - x) / (b - a)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hc : (Real.toNNReal (b - a)⁻¹ : ℝ) = (b - a)⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr (sub_pos.mpr hab).le)
    rw [Real.dist_eq, Real.dist_eq, hc]
    have heq : (b - x) / (b - a) - (b - y) / (b - a) = (y - x) * (b - a)⁻¹ := by ring
    rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le), abs_sub_comm y x]
    exact le_of_eq (by ring)
  have hnorm : LipschitzWith 1 (fun x : GKEK.Pos d => ‖x‖) := lipschitzWith_one_norm
  have hcomp : LipschitzWith
      (Real.toNNReal M * Real.toNNReal (b - a)⁻¹)
      (Real.smoothTransition ∘ (fun x : ℝ => (b - x) / (b - a)) ∘
        fun x : GKEK.Pos d => ‖x‖) := by
    simpa [mul_one] using hM.comp (harg.comp hnorm)
  change LipschitzWith _ (fun x : GKEK.Pos d =>
    Real.smoothTransition ((b - ‖x‖) / (b - a)))
  exact hcomp

private theorem eeTerminalGradientNormLeOfLipschitz {d : ℕ} {f : GKEK.Pos d → ℝ}
    {C : NNReal} (hL : LipschitzWith C f) (x : GKEK.Pos d) :
    ‖gradient f x‖ ≤ (C : ℝ) := by
  have hfd := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := x)
  have hnorm : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
    rw [← (InnerProductSpace.toDual ℝ (GKEK.Pos d)).norm_map]
    simp
  rw [hnorm]
  exact_mod_cast hfd

private noncomputable def eeTerminalTimeCutoff (R r t : ℝ) : ℝ :=
  Real.smoothTransition
      ((t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
        ((((r + R) / 2) ^ 2 - r ^ 2) / 2)) *
    (1 - Real.smoothTransition ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2))

private noncomputable def eeTerminalCutoffCandidate {d : ℕ} (R r : ℝ)
    (z : ℝ × GKEK.Phase d) : ℝ :=
  let s := (r + R) / 2
  eeTerminalTimeCutoff R r z.1 *
    eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q *
    eeTerminalRadialCutoff (d := d) r ((s + r) / 2) z.2.p

private theorem eeTerminalTimeCutoffSmooth {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrr : r < R) : ContDiff ℝ ∞ (eeTerminalTimeCutoff R r) := by
  have hs : 0 < (r + R) / 2 := by positivity
  have hsr : r < (r + R) / 2 := by linarith
  have hwidth : 0 < (((r + R) / 2) ^ 2 - r ^ 2) / 2 := by
    have hprod : 0 < ((r + R) / 2 - r) * ((r + R) / 2 + r) :=
      mul_pos (sub_pos.mpr hsr) (by positivity)
    nlinarith [hprod]
  have htime : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
        ((((r + R) / 2) ^ 2 - r ^ 2) / 2))) := by
    fun_prop
  have htime2 : ContDiff ℝ ∞ (fun t : ℝ =>
      1 - Real.smoothTransition ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2)) := by
    have hs2 : ((r + R) / 2) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hs)
    fun_prop
  change ContDiff ℝ ∞ (fun t : ℝ =>
    Real.smoothTransition ((t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
      ((((r + R) / 2) ^ 2 - r ^ 2) / 2)) *
    (1 - Real.smoothTransition ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2)))
  exact htime.mul htime2

private theorem eeTerminalTimeCutoffRange {R r t : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrr : r < R) : 0 ≤ eeTerminalTimeCutoff R r t ∧ eeTerminalTimeCutoff R r t ≤ 1 := by
  have hs : 0 < (r + R) / 2 := by positivity
  have hwidth : 0 < (((r + R) / 2) ^ 2 - r ^ 2) / 2 := by
    have hsr : r < (r + R) / 2 := by linarith
    nlinarith [mul_pos (sub_pos.mpr hsr) (by positivity : 0 < (r + R) / 2 + r)]
  have hfirst := Real.smoothTransition.nonneg
    ((t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
      ((((r + R) / 2) ^ 2 - r ^ 2) / 2))
  have hfirst1 := Real.smoothTransition.le_one
    ((t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
      ((((r + R) / 2) ^ 2 - r ^ 2) / 2))
  have hsecond := Real.smoothTransition.nonneg
    ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2)
  have hsecond1 := Real.smoothTransition.le_one
    ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2)
  change 0 ≤ Real.smoothTransition
      ((t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
        ((((r + R) / 2) ^ 2 - r ^ 2) / 2)) *
      (1 - Real.smoothTransition ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2)) ∧
    Real.smoothTransition
      ((t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
        ((((r + R) / 2) ^ 2 - r ^ 2) / 2)) *
      (1 - Real.smoothTransition ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2)) ≤ 1
  constructor
  · exact mul_nonneg hfirst (by linarith)
  · have hfac0 : 0 ≤ 1 - Real.smoothTransition
        ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2) := by linarith
    have hfac1 : 1 - Real.smoothTransition
        ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2) ≤ 1 := by linarith
    calc
      _ ≤ 1 * (1 - Real.smoothTransition
          ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_right hfirst1 hfac0
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hfac1 (by norm_num)
      _ = 1 := one_mul 1

private theorem eeTerminalTimeCutoffEqOne {R r t : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrr : r < R) (ht₁ : -r ^ 2 ≤ t) (ht₂ : t ≤ 0) :
    eeTerminalTimeCutoff R r t = 1 := by
  have hs : 0 < (r + R) / 2 := by positivity
  have hsr : r < (r + R) / 2 := by linarith
  have hwidth : 0 < (((r + R) / 2) ^ 2 - r ^ 2) / 2 := by
    nlinarith [mul_pos (sub_pos.mpr hsr) (by positivity : 0 < (r + R) / 2 + r)]
  have harg₁ : 1 ≤
      (t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
        ((((r + R) / 2) ^ 2 - r ^ 2) / 2) := by
    rw [le_div_iff₀ hwidth]
    nlinarith
  have harg₂ : (t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith
    · positivity
  change Real.smoothTransition
      ((t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
        ((((r + R) / 2) ^ 2 - r ^ 2) / 2)) *
      (1 - Real.smoothTransition ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2)) = 1
  rw [Real.smoothTransition.one_of_one_le harg₁,
    Real.smoothTransition.zero_of_nonpos harg₂]
  ring

private theorem eeTerminalRadialCutoffHasCompactSupport {d : ℕ} {a b : ℝ}
    (hab : a < b) :
    HasCompactSupport (eeTerminalRadialCutoff (d := d) a b) := by
  rw [hasCompactSupport_def]
  apply (isCompact_closedBall (0 : GKEK.Pos d) b).of_isClosed_subset
    (isClosed_tsupport _)
  change tsupport (eeTerminalRadialCutoff (d := d) a b) ⊆ Metric.closedBall 0 b
  apply closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  change eeTerminalRadialCutoff (d := d) a b x ≠ 0 at hx
  by_contra hnot
  have hnot' : ¬ ‖x‖ ≤ b := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
  have hz := eeTerminalRadialCutoffZero hab (le_of_not_ge hnot')
  exact hx hz

private theorem eeTerminalTimeCutoffHasCompactSupport {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    HasCompactSupport (eeTerminalTimeCutoff R r) := by
  rw [hasCompactSupport_def]
  let s : ℝ := (r + R) / 2
  let a : ℝ := -(s ^ 2 + r ^ 2) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  let K : Set ℝ := Set.Icc a (2 * s ^ 2)
  have hKcompact : IsCompact K := isCompact_Icc
  apply hKcompact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal ?_ hKcompact.isClosed
  intro t ht
  change eeTerminalTimeCutoff R r t ≠ 0 at ht
  change a ≤ t ∧ t ≤ 2 * s ^ 2
  constructor
  · by_contra hnot
    have hle : t ≤ a := le_of_not_ge hnot
    have hw : 0 < (s ^ 2 - r ^ 2) / 2 := by
      have hsr : r < s := by dsimp [s]; linarith
      nlinarith [mul_pos (sub_pos.mpr hsr) (by positivity : 0 < s + r)]
    have harg : (t - a) / ((s ^ 2 - r ^ 2) / 2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact hw.le
    have hzero := Real.smoothTransition.zero_of_nonpos harg
    have harg' : (t + (s ^ 2 + r ^ 2) / 2) / ((s ^ 2 - r ^ 2) / 2) =
        (t - a) / ((s ^ 2 - r ^ 2) / 2) := by dsimp [a]; ring
    have hzero' : Real.smoothTransition
        ((t + (s ^ 2 + r ^ 2) / 2) / ((s ^ 2 - r ^ 2) / 2)) = 0 := by
      rw [harg']
      exact hzero
    dsimp [eeTerminalTimeCutoff, s, a] at ht
    rw [hzero'] at ht
    norm_num at ht
  · by_contra hnot
    have hge : 2 * s ^ 2 ≤ t := le_of_not_ge hnot
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    have harg : 1 ≤ (t - s ^ 2) / s ^ 2 := by
      rw [le_div_iff₀ hs2]
      nlinarith
    have hone := Real.smoothTransition.one_of_one_le harg
    dsimp [eeTerminalTimeCutoff, s] at ht
    exact ht (by simp [s, hone])

private theorem eeTerminalTimeCutoffSupportBounds {R r t : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrr : r < R) (ht : eeTerminalTimeCutoff R r t ≠ 0) :
    -( ((r + R) / 2) ^ 2 + r ^ 2) / 2 ≤ t ∧
      t ≤ 2 * ((r + R) / 2) ^ 2 := by
  have hs : 0 < (r + R) / 2 := by positivity
  have hsr : r < (r + R) / 2 := by linarith
  have hw : 0 < (((r + R) / 2) ^ 2 - r ^ 2) / 2 := by
    nlinarith [mul_pos (sub_pos.mpr hsr) (by positivity : 0 < (r + R) / 2 + r)]
  constructor
  · by_contra hnot
    have hle : t ≤ -(((r + R) / 2) ^ 2 + r ^ 2) / 2 := le_of_not_ge hnot
    have harg : (t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
        ((((r + R) / 2) ^ 2 - r ^ 2) / 2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact hw.le
    have hzero := Real.smoothTransition.zero_of_nonpos harg
    apply ht
    dsimp [eeTerminalTimeCutoff]
    rw [hzero]
    ring
  · by_contra hnot
    have hge : 2 * ((r + R) / 2) ^ 2 ≤ t := le_of_not_ge hnot
    have hs2 : 0 < ((r + R) / 2) ^ 2 := sq_pos_of_pos hs
    have harg : 1 ≤ (t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2 := by
      rw [le_div_iff₀ hs2]
      nlinarith
    have hone := Real.smoothTransition.one_of_one_le harg
    apply ht
    dsimp [eeTerminalTimeCutoff]
    rw [hone]
    ring

private theorem eeTerminalRadialCutoffSupportBound {d : ℕ} {a b : ℝ}
    (hab : a < b) {x : GKEK.Pos d}
    (hx : eeTerminalRadialCutoff (d := d) a b x ≠ 0) : ‖x‖ < b := by
  by_contra hnot
  exact hx (eeTerminalRadialCutoffZero hab (le_of_not_gt hnot))

private def eeTerminalCutoffBox {d : ℕ} (R r : ℝ) : Set (ℝ × GKEK.Phase d) :=
  let s := (r + R) / 2
  let a := -((s ^ 2 + r ^ 2) / 2)
  let bq := (s ^ 3 + r ^ 3) / 2
  let bp := (s + r) / 2
  {z | z.1 ∈ Set.Icc a (2 * s ^ 2) ∧
    z.2.q ∈ Metric.closedBall 0 bq ∧ z.2.p ∈ Metric.closedBall 0 bp}

private theorem eeTerminalCutoffBoxIsCompact {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (_hrr : r < R) :
    IsCompact (eeTerminalCutoffBox (d := d) R r) := by
  let s : ℝ := (r + R) / 2
  let a : ℝ := -((s ^ 2 + r ^ 2) / 2)
  let bq : ℝ := (s ^ 3 + r ^ 3) / 2
  let bp : ℝ := (s + r) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hq : 0 < bq := by dsimp [bq]; positivity
  have hp : 0 < bp := by dsimp [bp]; positivity
  have hqcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd
  have hclosed : IsClosed (eeTerminalCutoffBox (d := d) R r) := by
    change IsClosed {z : ℝ × GKEK.Phase d | z.1 ∈ Set.Icc a (2 * s ^ 2) ∧
      z.2.q ∈ Metric.closedBall 0 bq ∧ z.2.p ∈ Metric.closedBall 0 bp}
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((Metric.isClosed_closedBall.preimage hqcont).inter
        (Metric.isClosed_closedBall.preimage hpcont))
  have hbounded : Bornology.IsBounded (eeTerminalCutoffBox (d := d) R r) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let C : ℝ := |a| + 2 * s ^ 2 + bq + bp + 1
    refine ⟨C, ?_⟩
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have htime : |z.1| ≤ |a| + 2 * s ^ 2 := by
      have hz' : z.1 ∈ Set.Icc a (2 * s ^ 2) := by
        change z.1 ∈ Set.Icc a (2 * s ^ 2) ∧ _ at hz
        exact hz.1
      rcases hz' with ⟨hlo, hhi⟩
      rw [abs_le]
      have hneg : -|a| ≤ a := neg_abs_le a
      have hs2 : 0 ≤ 2 * s ^ 2 := by positivity
      constructor
      · linarith
      · linarith [abs_nonneg a, hs2]
    have hqnorm : ‖z.2.q‖ ≤ bq := by
      have hmem : z.2.q ∈ Metric.closedBall 0 bq := hz.2.1
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hpnorm : ‖z.2.p‖ ≤ bp := by
      have hmem : z.2.p ∈ Metric.closedBall 0 bp := hz.2.2
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hphaseSq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (WithLp.prod_norm_sq_eq_of_L2 z.2)
    have hphase : ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := by
      nlinarith [sq_nonneg (‖z.2.q‖ + ‖z.2.p‖), norm_nonneg z.2.q,
        norm_nonneg z.2.p, norm_nonneg z.2]
    rw [Prod.norm_def]
    apply max_le
    · dsimp [C]
      linarith
    · calc
        ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := hphase
        _ ≤ bq + bp := add_le_add hqnorm hpnorm
        _ ≤ C := by dsimp [C]; nlinarith [abs_nonneg a, sq_nonneg s]
  exact (Metric.isCompact_iff_isClosed_bounded).2 ⟨hclosed, hbounded⟩

private theorem eeTerminalCutoffCandidateSmooth {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    ContDiff ℝ ∞ (eeTerminalCutoffCandidate (d := d) R r) := by
  let s : ℝ := (r + R) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : r < s := by dsimp [s]; linarith
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      eeTerminalTimeCutoff R r z.1) :=
    (eeTerminalTimeCutoffSmooth hR hr hrr).comp contDiff_fst
  have hqrad : ContDiff ℝ ∞
      (eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2)) :=
    eeTerminalRadialCutoffSmooth (by positivity) (by
      have hc : r ^ 3 < s ^ 3 := by
        exact pow_lt_pow_left₀ hsr (by positivity) (by norm_num)
      linarith)
  have hprad : ContDiff ℝ ∞
      (eeTerminalRadialCutoff (d := d) r ((s + r) / 2)) :=
    eeTerminalRadialCutoffSmooth hr (by linarith)
  have hqproj : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff.comp contDiff_snd
  have hpproj : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff.comp contDiff_snd
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q) :=
    hqrad.comp hqproj
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      eeTerminalRadialCutoff (d := d) r ((s + r) / 2) z.2.p) :=
    hprad.comp hpproj
  change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
    eeTerminalTimeCutoff R r z.1 *
      eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q *
      eeTerminalRadialCutoff (d := d) r ((s + r) / 2) z.2.p)
  exact htime.mul hq |>.mul hp

private theorem eeTerminalCutoffCandidateRange {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) (z : ℝ × GKEK.Phase d) :
    0 ≤ eeTerminalCutoffCandidate (d := d) R r z ∧
      eeTerminalCutoffCandidate (d := d) R r z ≤ 1 := by
  let s : ℝ := (r + R) / 2
  have hT := eeTerminalTimeCutoffRange (R := R) (r := r) (t := z.1) hR hr hrr
  have hQ := eeTerminalRadialCutoffRange (a := r ^ 3) (b := (s ^ 3 + r ^ 3) / 2) z.2.q
  have hP := eeTerminalRadialCutoffRange (a := r) (b := (s + r) / 2) z.2.p
  have hTQ : 0 ≤ eeTerminalTimeCutoff R r z.1 *
      eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q :=
    mul_nonneg hT.1 hQ.1
  have hTQle : eeTerminalTimeCutoff R r z.1 *
      eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q ≤ 1 := by
    calc
      _ ≤ 1 * eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q :=
        mul_le_mul_of_nonneg_right hT.2 hQ.1
      _ ≤ 1 := by simpa using hQ.2
  constructor
  · dsimp [eeTerminalCutoffCandidate]
    exact mul_nonneg hTQ hP.1
  · dsimp [eeTerminalCutoffCandidate]
    calc
      _ ≤ 1 * eeTerminalRadialCutoff (d := d) r ((s + r) / 2) z.2.p :=
        mul_le_mul_of_nonneg_right hTQle hP.1
      _ ≤ 1 := by simpa using hP.2

private theorem eeTerminalCutoffCandidateEqOne {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    {z : ℝ × GKEK.Phase d}
    (hz : z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)) :
    eeTerminalCutoffCandidate (d := d) R r z = 1 := by
  let s : ℝ := (r + R) / 2
  have htime : -r ^ 2 < z.1 ∧ z.1 ≤ 0 := by
    exact ⟨by simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz.1,
      by simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz.2.1⟩
  have hq : ‖z.2.q‖ < r ^ 3 := by
    simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz.2.2.1
  have hp : ‖z.2.p‖ < r := by
    simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz.2.2.2
  have hT := eeTerminalTimeCutoffEqOne hR hr hrr htime.1.le htime.2
  have hc : r ^ 3 < s ^ 3 := by
    exact pow_lt_pow_left₀ (by dsimp [s]; linarith) (by positivity) (by norm_num)
  have hQ := eeTerminalRadialCutoffEqOne (a := r ^ 3)
    (by linarith : r ^ 3 < (s ^ 3 + r ^ 3) / 2) hq.le
  have hP := eeTerminalRadialCutoffEqOne (a := r)
    (by linarith [show r < s by dsimp [s]; linarith] : r < (s + r) / 2) hp.le
  simp [eeTerminalCutoffCandidate, s, hT, hQ, hP]

private theorem eeTerminalCutoffCandidateSupportBox {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    tsupport (eeTerminalCutoffCandidate (d := d) R r) ⊆ eeTerminalCutoffBox R r := by
  apply closure_minimal ?_ (eeTerminalCutoffBoxIsCompact hR hr hrr).isClosed
  intro z hz
  change eeTerminalCutoffCandidate (d := d) R r z ≠ 0 at hz
  let s : ℝ := (r + R) / 2
  have hparts : eeTerminalTimeCutoff R r z.1 ≠ 0 ∧
      eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q ≠ 0 ∧
      eeTerminalRadialCutoff (d := d) r ((s + r) / 2) z.2.p ≠ 0 := by
    dsimp [eeTerminalCutoffCandidate] at hz
    rcases mul_ne_zero_iff.mp hz with ⟨hTQ, hP⟩
    rcases mul_ne_zero_iff.mp hTQ with ⟨hT, hQ⟩
    exact ⟨hT, hQ, hP⟩
  have ht := eeTerminalTimeCutoffSupportBounds hR hr hrr hparts.1
  have hq : ‖z.2.q‖ < (s ^ 3 + r ^ 3) / 2 :=
    eeTerminalRadialCutoffSupportBound (by
      have hsr : r < s := by dsimp [s]; linarith
      have hc : r ^ 3 < s ^ 3 :=
        pow_lt_pow_left₀ hsr (by positivity) (by norm_num)
      linarith) hparts.2.1
  have hp : ‖z.2.p‖ < (s + r) / 2 :=
    eeTerminalRadialCutoffSupportBound (by linarith [show r < s by dsimp [s]; linarith]) hparts.2.2
  change z.1 ∈ Set.Icc (-((s ^ 2 + r ^ 2) / 2)) (2 * s ^ 2) ∧
    z.2.q ∈ Metric.closedBall 0 ((s ^ 3 + r ^ 3) / 2) ∧
    z.2.p ∈ Metric.closedBall 0 ((s + r) / 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.mem_Icc]
    rcases ht with ⟨ht₁, ht₂⟩
    constructor
    · dsimp [s] at ht₁ ⊢
      nlinarith
    · dsimp [s] at ht₂ ⊢
      exact ht₂
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hq.le
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hp.le

private theorem eeTerminalCutoffCandidateHasCompactSupport {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    HasCompactSupport (eeTerminalCutoffCandidate (d := d) R r) := by
  rw [hasCompactSupport_def]
  exact IsCompact.of_isClosed_subset (eeTerminalCutoffBoxIsCompact hR hr hrr)
    (isClosed_tsupport _) (eeTerminalCutoffCandidateSupportBox hR hr hrr)

private theorem eeTerminalCutoffCandidateSupportInside {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    tsupport (eeTerminalCutoffCandidate (d := d) R r) ⊆
      {z : ℝ × GKEK.Phase d | -((r + R) / 2) ^ 2 < z.1 ∧
        ‖z.2.q‖ < ((r + R) / 2) ^ 3 ∧ ‖z.2.p‖ < (r + R) / 2} := by
  have hs : r < (r + R) / 2 := by linarith
  have hbox := eeTerminalCutoffCandidateSupportBox (d := d) hR hr hrr
  intro z hz
  have hz' := hbox hz
  change z.1 ∈ Set.Icc (-((((r + R) / 2) ^ 2 + r ^ 2) / 2))
      (2 * ((r + R) / 2) ^ 2) ∧
    z.2.q ∈ Metric.closedBall 0 ((((r + R) / 2) ^ 3 + r ^ 3) / 2) ∧
    z.2.p ∈ Metric.closedBall 0 (((r + R) / 2 + r) / 2) at hz'
  rcases hz' with ⟨ht, hq, hp⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.mem_Icc] at ht
    have hc : r ^ 3 < ((r + R) / 2) ^ 3 := by
      exact pow_lt_pow_left₀ hs (by positivity) (by norm_num)
    have hsq : r ^ 2 < ((r + R) / 2) ^ 2 := by
      exact pow_lt_pow_left₀ hs (by positivity) (by norm_num)
    nlinarith [hc, hsq]
  · rw [Metric.mem_closedBall, dist_zero_right] at hq
    have hpow : r ^ 3 < ((r + R) / 2) ^ 3 := by
      exact pow_lt_pow_left₀ hs (by positivity) (by norm_num)
    nlinarith
  · rw [Metric.mem_closedBall, dist_zero_right] at hp
    nlinarith

private theorem eeTerminalCutoffCandidateCore {d : ℕ} (R r : ℝ)
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    ∃ χ : ℝ × GKEK.Phase d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0), χ z = 1) ∧
      tsupport χ ⊆ {z : ℝ × GKEK.Phase d | -((r + R) / 2) ^ 2 < z.1 ∧
        ‖z.2.q‖ < ((r + R) / 2) ^ 3 ∧ ‖z.2.p‖ < (r + R) / 2} ∧
      χ = eeTerminalCutoffCandidate R r := by
  refine ⟨eeTerminalCutoffCandidate R r, eeTerminalCutoffCandidateSmooth hR hr hrr,
    eeTerminalCutoffCandidateHasCompactSupport hR hr hrr, ?_, ?_, ?_, rfl⟩
  · exact eeTerminalCutoffCandidateRange hR hr hrr
  · intro z hz
    exact eeTerminalCutoffCandidateEqOne hR hr hrr hz
  · exact eeTerminalCutoffCandidateSupportInside hR hr hrr

private noncomputable def eeTerminalCutoffSlope : ℝ :=
  Classical.choose eeTerminalSmoothTransitionLipschitz

private theorem eeTerminalCutoffSlopeSpec :
    0 < eeTerminalCutoffSlope ∧
      LipschitzWith (Real.toNNReal eeTerminalCutoffSlope) Real.smoothTransition :=
  Classical.choose_spec eeTerminalSmoothTransitionLipschitz

private theorem eeTerminalOneSubLipschitz {E : Type*} [PseudoMetricSpace E]
    {C : NNReal} {f : E → ℝ} (hf : LipschitzWith C f) :
    LipschitzWith C (fun x => 1 - f x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  calc
    |(1 - f x) - (1 - f y)| = |f y - f x| := by congr 1; ring
    _ = dist (f x) (f y) := by rw [Real.dist_eq, abs_sub_comm]
    _ ≤ C * dist x y := hf.dist_le_mul x y

private theorem eeTerminalConstMulLipschitz {E : Type*} [PseudoMetricSpace E]
    {C : NNReal} {f : E → ℝ} (hf : LipschitzWith C f)
    {c : ℝ} (hc : |c| ≤ 1) :
    LipschitzWith C (fun x => c * f x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hfxy : |f x - f y| ≤ (C : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hf.dist_le_mul x y
  calc
    |c * f x - c * f y| = |c| * |f x - f y| := by rw [← abs_mul]; congr 1; ring
    _ ≤ |c| * ((C : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left hfxy (abs_nonneg c)
    _ ≤ 1 * ((C : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = C * dist x y := by simp

private theorem eeTerminalProductLipschitzUnitInterval {E : Type*} [PseudoMetricSpace E]
    {C D : NNReal} {f g : E → ℝ}
    (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (hfRange : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hgRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    LipschitzWith (C + D) (fun x => f x * g x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hfx : |f x - f y| ≤ (C : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hf.dist_le_mul x y
  have hgx : |g x - g y| ≤ (D : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hg.dist_le_mul x y
  have hdecomp : f x * g x - f y * g y =
      (f x - f y) * g x + f y * (g x - g y) := by ring
  have hgy : |g x| ≤ 1 := by rw [abs_of_nonneg (hgRange x).1]; exact (hgRange x).2
  have hfy : |f y| ≤ 1 := by rw [abs_of_nonneg (hfRange y).1]; exact (hfRange y).2
  have hbound : |f x * g x - f y * g y| ≤
      (C : ℝ) * dist x y + (D : ℝ) * dist x y := by
    calc
      |f x * g x - f y * g y| ≤
          |f x - f y| * |g x| + |f y| * |g x - g y| := by
        rw [hdecomp]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (C : ℝ) * dist x y + (D : ℝ) * dist x y := by
        apply add_le_add
        · calc
            |f x - f y| * |g x| ≤ |f x - f y| * 1 :=
              mul_le_mul_of_nonneg_left hgy (abs_nonneg _)
            _ ≤ (C : ℝ) * dist x y := by simpa using hfx
        · calc
            |f y| * |g x - g y| ≤ 1 * |g x - g y| :=
              mul_le_mul_of_nonneg_right hfy (abs_nonneg _)
            _ ≤ 1 * ((D : ℝ) * dist x y) :=
              mul_le_mul_of_nonneg_left hgx (by positivity)
            _ = (D : ℝ) * dist x y := one_mul _
  simpa [Real.dist_eq, NNReal.coe_add, add_mul] using hbound

private theorem eeTerminalAffineTransitionLipschitz {a b : ℝ} (hb : 0 < b) :
    LipschitzWith
      (Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal b⁻¹)
      (fun x : ℝ => Real.smoothTransition ((x - a) / b)) := by
  have harg : LipschitzWith (Real.toNNReal b⁻¹)
      (fun x : ℝ => (x - a) / b) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hc : (Real.toNNReal b⁻¹ : ℝ) = b⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr hb.le)
    rw [Real.dist_eq, Real.dist_eq, hc]
    have heq : (x - a) / b - (y - a) / b = (x - y) * b⁻¹ := by ring
    rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hb.le)]
    exact le_of_eq (by rw [abs_sub_comm]; ring)
  change LipschitzWith _ (Real.smoothTransition ∘ fun x : ℝ => (x - a) / b)
  exact eeTerminalCutoffSlopeSpec.2.comp harg

private theorem eeTerminalTimeCutoffLipschitz {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrr : r < R) :
    LipschitzWith
      ((Real.toNNReal eeTerminalCutoffSlope *
          Real.toNNReal ((((r + R) / 2) ^ 2 - r ^ 2) / 2)⁻¹) +
        (Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal (((r + R) / 2) ^ 2)⁻¹))
      (eeTerminalTimeCutoff R r) := by
  let s : ℝ := (r + R) / 2
  let w : ℝ := (s ^ 2 - r ^ 2) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : r < s := by dsimp [s]; linarith
  have hw : 0 < w := by
    dsimp [w]
    nlinarith [mul_pos (sub_pos.mpr hsr) (show 0 < s + r by positivity)]
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hfirst : LipschitzWith (Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal w⁻¹)
      (fun t : ℝ => Real.smoothTransition ((t + (s ^ 2 + r ^ 2) / 2) / w)) := by
    simpa [sub_neg_eq_add] using
      (eeTerminalAffineTransitionLipschitz (a := -((s ^ 2 + r ^ 2) / 2)) hw)
  have hsecond : LipschitzWith (Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal (s ^ 2)⁻¹)
      (fun t : ℝ => 1 - Real.smoothTransition ((t - s ^ 2) / s ^ 2)) := by
    simpa using eeTerminalOneSubLipschitz
      (eeTerminalAffineTransitionLipschitz (a := s ^ 2) hs2)
  have hfirstRange : ∀ t : ℝ,
      0 ≤ Real.smoothTransition ((t + (s ^ 2 + r ^ 2) / 2) / w) ∧
      Real.smoothTransition ((t + (s ^ 2 + r ^ 2) / 2) / w) ≤ 1 := by
    intro t
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsecondRange : ∀ t : ℝ,
      0 ≤ 1 - Real.smoothTransition ((t - s ^ 2) / s ^ 2) ∧
      1 - Real.smoothTransition ((t - s ^ 2) / s ^ 2) ≤ 1 := by
    intro t
    constructor
    · linarith [Real.smoothTransition.le_one ((t - s ^ 2) / s ^ 2)]
    · linarith [Real.smoothTransition.nonneg ((t - s ^ 2) / s ^ 2)]
  change LipschitzWith
    ((Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal w⁻¹) +
      (Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal (s ^ 2)⁻¹))
    (fun t : ℝ => Real.smoothTransition ((t + (s ^ 2 + r ^ 2) / 2) / w) *
      (1 - Real.smoothTransition ((t - s ^ 2) / s ^ 2)))
  exact eeTerminalProductLipschitzUnitInterval hfirst hsecond hfirstRange hsecondRange

private theorem eeTerminalRadialCutoffGradientBound {d : ℕ} {a b : ℝ}
    (hab : a < b) (x : GKEK.Pos d) :
    ‖gradient (eeTerminalRadialCutoff (d := d) a b) x‖ ≤
      eeTerminalCutoffSlope / (b - a) := by
  have hLip := eeTerminalRadialCutoffLipschitz (d := d) hab
    (M := eeTerminalCutoffSlope) eeTerminalCutoffSlopeSpec.2
  have hgrad := eeTerminalGradientNormLeOfLipschitz hLip x
  have hMcoe : (Real.toNNReal eeTerminalCutoffSlope : ℝ) = eeTerminalCutoffSlope :=
    Real.coe_toNNReal _ eeTerminalCutoffSlopeSpec.1.le
  have hinv : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hab).le
  have hInvcoe : (Real.toNNReal (b - a)⁻¹ : ℝ) = (b - a)⁻¹ :=
    Real.coe_toNNReal _ hinv
  have hcoe : ((Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal (b - a)⁻¹ : NNReal) : ℝ) =
      eeTerminalCutoffSlope / (b - a) := by
    rw [NNReal.coe_mul, hMcoe, hInvcoe]
    ring
  simpa [hcoe] using hgrad

private theorem eeTerminalDerivAbsLeOfLipschitz {f : ℝ → ℝ} {C : NNReal}
    (hLip : LipschitzWith C f) (x : ℝ) :
    |deriv f x| ≤ (C : ℝ) := by
  have hfd := norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := x)
  calc
    |deriv f x| = ‖deriv f x‖ := (Real.norm_eq_abs _).symm
    _ = ‖fderiv ℝ f x‖ := norm_deriv_eq_norm_fderiv
    _ ≤ C := hfd

private theorem eeTerminalCutoffCandidateTimeDerivativeBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    |GKEK.dT (eeTerminalCutoffCandidate R r) z| ≤
      (Real.toNNReal eeTerminalCutoffSlope *
          Real.toNNReal ((((r + R) / 2) ^ 2 - r ^ 2) / 2)⁻¹ : NNReal) +
        (Real.toNNReal eeTerminalCutoffSlope *
          Real.toNNReal (((r + R) / 2) ^ 2)⁻¹ : NNReal) := by
  let c := eeTerminalRadialCutoff (d := d) (r ^ 3)
      ((((r + R) / 2) ^ 3 + r ^ 3) / 2) z.2.q *
    eeTerminalRadialCutoff (d := d) r ((((r + R) / 2) + r) / 2) z.2.p
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (eeTerminalRadialCutoffRange _).1 (eeTerminalRadialCutoffRange _).1
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have hq := (eeTerminalRadialCutoffRange
      (d := d) (a := r ^ 3) (b := (((r + R) / 2) ^ 3 + r ^ 3) / 2) z.2.q)
    have hp := (eeTerminalRadialCutoffRange
      (d := d) (a := r) (b := (((r + R) / 2) + r) / 2) z.2.p)
    nlinarith [mul_le_mul_of_nonneg_right hq.2 hp.1]
  have hLip0 := eeTerminalTimeCutoffLipschitz hR hr hrr
  have hLip := eeTerminalConstMulLipschitz hLip0 (by rw [abs_of_nonneg hc0]; exact hc1)
  have hslice : (fun t : ℝ => eeTerminalCutoffCandidate R r (t, z.2)) =
      fun t => c * eeTerminalTimeCutoff R r t := by
    funext t
    simp [eeTerminalCutoffCandidate, c, mul_assoc, mul_comm]
  change |deriv (fun t : ℝ => eeTerminalCutoffCandidate R r (t, z.2)) z.1| ≤ _
  rw [hslice]
  exact eeTerminalDerivAbsLeOfLipschitz hLip z.1

private theorem eeTerminalCutoffCandidatePGradientBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    ‖GKEK.gradP (eeTerminalCutoffCandidate R r) z‖ ≤
      4 * eeTerminalCutoffSlope / (R - r) := by
  let s : ℝ := (r + R) / 2
  let b : ℝ := (s + r) / 2
  let c := eeTerminalTimeCutoff R r z.1 *
    eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q
  have hs : r < s := by dsimp [s]; linarith
  have hb : r < b := by dsimp [b]; linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (eeTerminalTimeCutoffRange hR hr hrr).1
      (eeTerminalRadialCutoffRange _).1
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have ht := eeTerminalTimeCutoffRange (R := R) (r := r) (t := z.1) hR hr hrr
    have hq := eeTerminalRadialCutoffRange
      (d := d) (a := r ^ 3) (b := (s ^ 3 + r ^ 3) / 2) z.2.q
    nlinarith [mul_le_mul_of_nonneg_right ht.2 hq.1]
  have hradLip := eeTerminalRadialCutoffLipschitz (d := d) (a := r) (b := b) hb
    (M := eeTerminalCutoffSlope) eeTerminalCutoffSlopeSpec.2
  have hLip := eeTerminalConstMulLipschitz hradLip (by rw [abs_of_nonneg hc0]; exact hc1)
  have hslice : (fun p : GKEK.Pos d =>
      eeTerminalCutoffCandidate R r (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => c * eeTerminalRadialCutoff (d := d) r b p := by
    funext p
    simp [eeTerminalCutoffCandidate, c, s, b, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      mul_comm]
  have hgrad := eeTerminalGradientNormLeOfLipschitz hLip z.2.p
  have hMcoe : (Real.toNNReal eeTerminalCutoffSlope : ℝ) = eeTerminalCutoffSlope :=
    Real.coe_toNNReal _ eeTerminalCutoffSlopeSpec.1.le
  have hgap : b - r = (R - r) / 4 := by dsimp [b, s]; ring
  have hgapPos : 0 < b - r := sub_pos.mpr hb
  have hinv : 0 ≤ (b - r)⁻¹ := inv_nonneg.mpr hgapPos.le
  have hInvcoe : (Real.toNNReal (b - r)⁻¹ : ℝ) = (b - r)⁻¹ :=
    Real.coe_toNNReal _ hinv
  have hcoe : ((Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal (b - r)⁻¹ : NNReal) : ℝ) =
      eeTerminalCutoffSlope / (b - r) := by
    rw [NNReal.coe_mul, hMcoe, hInvcoe]
    ring
  have hgrad' :
      ‖GKEK.gradP (eeTerminalCutoffCandidate R r) z‖ ≤
        eeTerminalCutoffSlope / (b - r) := by
    have hgradEq : GKEK.gradP (eeTerminalCutoffCandidate R r) z =
        gradient (fun p => eeTerminalCutoffCandidate R r (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := rfl
    rw [hgradEq, hslice]
    simpa [hcoe] using hgrad
  have hden : 0 < R - r := sub_pos.mpr hrr
  have hfinal : eeTerminalCutoffSlope / (b - r) = 4 * eeTerminalCutoffSlope / (R - r) := by
    rw [hgap]
    field_simp
  rw [← hfinal]
  exact hgrad'

private theorem eeTerminalCutoffCandidateQGradientBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    ‖GKEK.gradQ (eeTerminalCutoffCandidate R r) z‖ ≤
      4 * eeTerminalCutoffSlope / (3 * r ^ 2 * (R - r)) := by
  let s : ℝ := (r + R) / 2
  let a : ℝ := r ^ 3
  let b : ℝ := (s ^ 3 + r ^ 3) / 2
  let c := eeTerminalTimeCutoff R r z.1 *
    eeTerminalRadialCutoff (d := d) r ((s + r) / 2) z.2.p
  have hs : r < s := by dsimp [s]; linarith
  have hsb : 0 < s := by dsimp [s]; positivity
  have hab : a < b := by
    dsimp [a, b]
    have hfactor : 0 < s ^ 2 + s * r + r ^ 2 := by positivity
    have : 0 < s ^ 3 - r ^ 3 := by
      nlinarith [mul_pos (sub_pos.mpr hs) hfactor]
    linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (eeTerminalTimeCutoffRange hR hr hrr).1
      (eeTerminalRadialCutoffRange _).1
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have ht := eeTerminalTimeCutoffRange (R := R) (r := r) (t := z.1) hR hr hrr
    have hp := eeTerminalRadialCutoffRange
      (d := d) (a := r) (b := (s + r) / 2) z.2.p
    nlinarith [mul_le_mul_of_nonneg_right ht.2 hp.1]
  have hradLip := eeTerminalRadialCutoffLipschitz (d := d) (a := a) (b := b) hab
    (M := eeTerminalCutoffSlope) eeTerminalCutoffSlopeSpec.2
  have hLip := eeTerminalConstMulLipschitz hradLip (by rw [abs_of_nonneg hc0]; exact hc1)
  have hslice : (fun q : GKEK.Pos d =>
      eeTerminalCutoffCandidate R r (z.1, GKEK.Phase.mk q z.2.p)) =
      fun q => c * eeTerminalRadialCutoff (d := d) a b q := by
    funext q
    simp [eeTerminalCutoffCandidate, c, s, a, b, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, mul_comm]
    ring
  have hgrad := eeTerminalGradientNormLeOfLipschitz hLip z.2.q
  have hMcoe : (Real.toNNReal eeTerminalCutoffSlope : ℝ) = eeTerminalCutoffSlope :=
    Real.coe_toNNReal _ eeTerminalCutoffSlopeSpec.1.le
  have hgapPos : 0 < b - a := sub_pos.mpr hab
  have hinv : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr hgapPos.le
  have hInvcoe : (Real.toNNReal (b - a)⁻¹ : ℝ) = (b - a)⁻¹ :=
    Real.coe_toNNReal _ hinv
  have hcoe : ((Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal (b - a)⁻¹ : NNReal) : ℝ) =
      eeTerminalCutoffSlope / (b - a) := by
    rw [NNReal.coe_mul, hMcoe, hInvcoe]
    ring
  have hgrad' :
      ‖GKEK.gradQ (eeTerminalCutoffCandidate R r) z‖ ≤
        eeTerminalCutoffSlope / (b - a) := by
    have hgradEq : GKEK.gradQ (eeTerminalCutoffCandidate R r) z =
        gradient (fun q => eeTerminalCutoffCandidate R r (z.1, GKEK.Phase.mk q z.2.p)) z.2.q := rfl
    rw [hgradEq, hslice]
    simpa [hcoe] using hgrad
  have hgapFormula : b - a = (s - r) * (s ^ 2 + s * r + r ^ 2) / 2 := by
    dsimp [a, b]
    ring
  have hsr : s - r = (R - r) / 2 := by dsimp [s]; ring
  have hr2s2 : r ^ 2 ≤ s ^ 2 := by nlinarith [hs, hr]
  have hr2sr : r ^ 2 ≤ s * r := by nlinarith [hs, hr]
  have hsum : 3 * r ^ 2 ≤ s ^ 2 + s * r + r ^ 2 := by nlinarith
  have hgapLower : 3 * r ^ 2 * (R - r) / 4 ≤ b - a := by
    rw [hgapFormula, hsr]
    have hnonneg : 0 ≤ (R - r) / 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsum hnonneg]
  have hden : 0 < 3 * r ^ 2 * (R - r) :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr)) (sub_pos.mpr hrr)
  have hscaled : eeTerminalCutoffSlope / (b - a) ≤
      4 * eeTerminalCutoffSlope / (3 * r ^ 2 * (R - r)) := by
    rw [div_le_div_iff₀ hgapPos hden]
    have hfactor : 0 ≤ 4 * eeTerminalCutoffSlope :=
      mul_nonneg (by norm_num) eeTerminalCutoffSlopeSpec.1.le
    have hmul := mul_le_mul_of_nonneg_left hgapLower hfactor
    nlinarith [hmul]
  exact hgrad'.trans hscaled

private theorem eeTerminalCutoffCandidateTimeDerivativeRealBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    |GKEK.dT (eeTerminalCutoffCandidate R r) z| ≤
      2 * eeTerminalCutoffSlope / ((R - r) * r) +
        eeTerminalCutoffSlope * R / ((R - r) * r ^ 2) := by
  let s : ℝ := (r + R) / 2
  let w : ℝ := (s ^ 2 - r ^ 2) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : r < s := by dsimp [s]; linarith
  have hw : 0 < w := by
    dsimp [w]
    nlinarith [mul_pos (sub_pos.mpr hsr) (show 0 < s + r by positivity)]
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hdelta : 0 < R - r := sub_pos.mpr hrr
  have hdeltaR : (R - r) * r / 2 ≤ w := by
    have hsr' : s - r = (R - r) / 2 := by dsimp [s]; ring
    have hwidth : w = (s - r) * (s + r) / 2 := by dsimp [w]; ring
    have hsum : 2 * r ≤ s + r := by linarith
    rw [hwidth, hsr']
    have hfac : 0 ≤ (R - r) / 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hfac]
  have hinvW : 0 ≤ w⁻¹ := inv_nonneg.mpr hw.le
  have hinvS : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.mpr hs2.le
  have hWcoe : (Real.toNNReal w⁻¹ : ℝ) = w⁻¹ := Real.coe_toNNReal _ hinvW
  have hScoe : (Real.toNNReal (s ^ 2)⁻¹ : ℝ) = (s ^ 2)⁻¹ :=
    Real.coe_toNNReal _ hinvS
  have hMcoe : (Real.toNNReal eeTerminalCutoffSlope : ℝ) = eeTerminalCutoffSlope :=
    Real.coe_toNNReal _ eeTerminalCutoffSlopeSpec.1.le
  have hcoeff :
      ((Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal w⁻¹) +
          (Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal (s ^ 2)⁻¹) : NNReal) =
        (eeTerminalCutoffSlope / w + eeTerminalCutoffSlope / s ^ 2 : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hMcoe, hWcoe, hScoe]
    ring
  have htime := eeTerminalCutoffCandidateTimeDerivativeBound hR hr hrr z
  have htimeReal : |GKEK.dT (eeTerminalCutoffCandidate R r) z| ≤
      eeTerminalCutoffSlope / w + eeTerminalCutoffSlope / s ^ 2 := by
    calc
      |GKEK.dT (eeTerminalCutoffCandidate R r) z| ≤
          ((Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal w⁻¹) +
            (Real.toNNReal eeTerminalCutoffSlope * Real.toNNReal (s ^ 2)⁻¹) : NNReal) := htime
      _ = eeTerminalCutoffSlope / w + eeTerminalCutoffSlope / s ^ 2 := hcoeff
  have hδr : 0 < (R - r) * r := mul_pos hdelta hr
  have hfirst : eeTerminalCutoffSlope / w ≤ 2 * eeTerminalCutoffSlope / ((R - r) * r) := by
    rw [div_le_div_iff₀ hw hδr]
    have hfactor : 0 ≤ 2 * eeTerminalCutoffSlope :=
      mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) eeTerminalCutoffSlopeSpec.1.le
    have hmul := mul_le_mul_of_nonneg_left hdeltaR hfactor
    nlinarith [hmul]
  have hr2s2 : r ^ 2 ≤ s ^ 2 := by nlinarith [hsr, hr]
  have hsecond₁ : eeTerminalCutoffSlope / s ^ 2 ≤ eeTerminalCutoffSlope / r ^ 2 := by
    rw [div_le_div_iff₀ hs2 (sq_pos_of_pos hr)]
    exact mul_le_mul_of_nonneg_left hr2s2 eeTerminalCutoffSlopeSpec.1.le
  have hratio : 1 ≤ R / (R - r) := by
    rw [le_div_iff₀ hdelta]
    nlinarith [hr]
  have hsecond₂ : eeTerminalCutoffSlope / r ^ 2 ≤
      eeTerminalCutoffSlope * R / ((R - r) * r ^ 2) := by
    have hbase : eeTerminalCutoffSlope / r ^ 2 ≤
        (eeTerminalCutoffSlope / r ^ 2) * (R / (R - r)) := by
      simpa using mul_le_mul_of_nonneg_left hratio
        (div_nonneg eeTerminalCutoffSlopeSpec.1.le (sq_nonneg r))
    have heq : (eeTerminalCutoffSlope / r ^ 2) * (R / (R - r)) =
        eeTerminalCutoffSlope * R / ((R - r) * r ^ 2) := by
      field_simp
    rw [← heq]
    exact hbase
  calc
    |GKEK.dT (eeTerminalCutoffCandidate R r) z| ≤
        eeTerminalCutoffSlope / w + eeTerminalCutoffSlope / s ^ 2 := htimeReal
    _ ≤ 2 * eeTerminalCutoffSlope / ((R - r) * r) +
          eeTerminalCutoffSlope * R / ((R - r) * r ^ 2) :=
      add_le_add hfirst (hsecond₁.trans hsecond₂)

private theorem eeTerminalCutoffCandidateQTransportBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    |inner ℝ z.2.p (GKEK.gradQ (eeTerminalCutoffCandidate R r) z)| ≤
      4 * eeTerminalCutoffSlope * R / (3 * r ^ 2 * (R - r)) := by
  let s : ℝ := (r + R) / 2
  let b : ℝ := (s + r) / 2
  let c := eeTerminalTimeCutoff R r z.1 *
    eeTerminalRadialCutoff (d := d) r b z.2.p
  have hs : r < s := by dsimp [s]; linarith
  have hb : r < b := by dsimp [b]; linarith
  have hslice : (fun q : GKEK.Pos d =>
      eeTerminalCutoffCandidate R r (z.1, GKEK.Phase.mk q z.2.p)) =
      fun q => c * eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) q := by
    funext q
    simp [eeTerminalCutoffCandidate, c, s, b, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, mul_comm]
    ring
  have hgradEq : GKEK.gradQ (eeTerminalCutoffCandidate R r) z =
      gradient (fun q => eeTerminalCutoffCandidate R r (z.1, GKEK.Phase.mk q z.2.p)) z.2.q := rfl
  have hgradBound := eeTerminalCutoffCandidateQGradientBound hR hr hrr z
  by_cases hc : c = 0
  · have hconst : (fun q : GKEK.Pos d =>
        c * eeTerminalRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) q) =
        fun _ => (0 : ℝ) := by
      funext q
      simp [hc]
    have hzero : GKEK.gradQ (eeTerminalCutoffCandidate R r) z = 0 := by
      rw [hgradEq, hslice, hconst]
      simp
    have hden : 0 < 3 * r ^ 2 * (R - r) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr)) (sub_pos.mpr hrr)
    have hn : 0 ≤ 4 * eeTerminalCutoffSlope * R :=
      mul_nonneg (mul_nonneg (by norm_num) eeTerminalCutoffSlopeSpec.1.le) hR.le
    have hnonneg : 0 ≤ 4 * eeTerminalCutoffSlope * R / (3 * r ^ 2 * (R - r)) :=
      div_nonneg hn hden.le
    simpa [hzero] using hnonneg
  · have hpRadial : eeTerminalRadialCutoff (d := d) r b z.2.p ≠ 0 := by
      intro hzero
      apply hc
      simp [c, hzero]
    have hpOut : ‖z.2.p‖ < b := by
      by_contra hnot
      have hz := eeTerminalRadialCutoffZero (d := d) (a := r) (b := b) hb
        (le_of_not_gt hnot)
      exact hpRadial hz
    have hsR : s ≤ R := by dsimp [s]; linarith
    have hpR : ‖z.2.p‖ ≤ R := by dsimp [b] at hpOut; nlinarith
    have hgradNonneg : 0 ≤ ‖GKEK.gradQ (eeTerminalCutoffCandidate R r) z‖ := norm_nonneg _
    have hinner := abs_real_inner_le_norm z.2.p (GKEK.gradQ (eeTerminalCutoffCandidate R r) z)
    have hqbound : 0 ≤ 4 * eeTerminalCutoffSlope / (3 * r ^ 2 * (R - r)) := by
      apply div_nonneg
      · exact mul_nonneg (by norm_num) eeTerminalCutoffSlopeSpec.1.le
      · exact le_of_lt (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr))
          (sub_pos.mpr hrr))
    have hprod : ‖z.2.p‖ * ‖GKEK.gradQ (eeTerminalCutoffCandidate R r) z‖ ≤
        R * (4 * eeTerminalCutoffSlope / (3 * r ^ 2 * (R - r))) :=
      mul_le_mul hpR hgradBound hgradNonneg (by positivity)
    calc
      |inner ℝ z.2.p (GKEK.gradQ (eeTerminalCutoffCandidate R r) z)| ≤
          ‖z.2.p‖ * ‖GKEK.gradQ (eeTerminalCutoffCandidate R r) z‖ := hinner
      _ ≤ R * (4 * eeTerminalCutoffSlope / (3 * r ^ 2 * (R - r))) := hprod
      _ = 4 * eeTerminalCutoffSlope * R / (3 * r ^ 2 * (R - r)) := by ring

private theorem eeTerminalCutoffCandidateTransportBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    |GKEK.kineticTransport (eeTerminalCutoffCandidate R r) z| ≤
      10 * eeTerminalCutoffSlope *
        ((R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * (r ^ 2)⁻¹) := by
  let δ : ℝ := R - r
  have hδ : 0 < δ := by dsimp [δ]; exact sub_pos.mpr hrr
  have htime := eeTerminalCutoffCandidateTimeDerivativeRealBound hR hr hrr z
  have hq := eeTerminalCutoffCandidateQTransportBound hR hr hrr z
  have htimeEq :
      2 * eeTerminalCutoffSlope / (δ * r) +
          eeTerminalCutoffSlope * R / (δ * r ^ 2) =
        2 * eeTerminalCutoffSlope * (δ⁻¹ * r⁻¹) +
          eeTerminalCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) := by
    field_simp
  have hqTarget :
      4 * eeTerminalCutoffSlope * R / (3 * r ^ 2 * δ) ≤
        2 * eeTerminalCutoffSlope * R / (δ * r ^ 2) := by
    have hden₁ : 0 < 3 * r ^ 2 * δ :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr)) hδ
    have hden₂ : 0 < δ * r ^ 2 := mul_pos hδ (sq_pos_of_pos hr)
    rw [div_le_div_iff₀ hden₁ hden₂]
    ring_nf
    have hfactor : 0 < eeTerminalCutoffSlope * R * δ * r ^ 2 :=
      mul_pos (mul_pos (mul_pos eeTerminalCutoffSlopeSpec.1 hR) hδ) (sq_pos_of_pos hr)
    nlinarith [hfactor]
  have hqEq : 2 * eeTerminalCutoffSlope * R / (δ * r ^ 2) =
      2 * eeTerminalCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) := by
    field_simp
  have htime' : |GKEK.dT (eeTerminalCutoffCandidate R r) z| ≤
      2 * eeTerminalCutoffSlope * (δ⁻¹ * r⁻¹) +
        eeTerminalCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) := by
    rw [← htimeEq]
    exact htime
  have hq' : |inner ℝ z.2.p (GKEK.gradQ (eeTerminalCutoffCandidate R r) z)| ≤
      2 * eeTerminalCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) := by
    rw [← hqEq]
    exact hq.trans hqTarget
  have hA : 0 ≤ δ⁻¹ * r⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hδ.le) (inv_nonneg.mpr hr.le)
  have hB : 0 ≤ R * δ⁻¹ * (r ^ 2)⁻¹ := by
    exact mul_nonneg (mul_nonneg hR.le (inv_nonneg.mpr hδ.le))
      (inv_nonneg.mpr (sq_nonneg r))
  have hsum : |GKEK.dT (eeTerminalCutoffCandidate R r) z| +
      |inner ℝ z.2.p (GKEK.gradQ (eeTerminalCutoffCandidate R r) z)| ≤
      10 * eeTerminalCutoffSlope * (δ⁻¹ * r⁻¹ + R * δ⁻¹ * (r ^ 2)⁻¹) := by
    calc
      _ ≤ 2 * eeTerminalCutoffSlope * (δ⁻¹ * r⁻¹) +
            eeTerminalCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) +
            2 * eeTerminalCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) :=
        add_le_add htime' hq'
      _ ≤ 10 * eeTerminalCutoffSlope * (δ⁻¹ * r⁻¹ + R * δ⁻¹ * (r ^ 2)⁻¹) := by
        nlinarith [eeTerminalCutoffSlopeSpec.1]
  unfold GKEK.kineticTransport
  calc
    |GKEK.dT (eeTerminalCutoffCandidate R r) z +
        inner ℝ z.2.p (GKEK.gradQ (eeTerminalCutoffCandidate R r) z)| ≤
        |GKEK.dT (eeTerminalCutoffCandidate R r) z| +
          |inner ℝ z.2.p (GKEK.gradQ (eeTerminalCutoffCandidate R r) z)| := abs_add_le _ _
    _ ≤ 10 * eeTerminalCutoffSlope * (δ⁻¹ * r⁻¹ + R * δ⁻¹ * (r ^ 2)⁻¹) := hsum

/-- Cutoff component for the terminal test step in the proof of the kinetic energy estimate. -/
theorem energyTerminalCutoffWitness {d : ℕ} :
    ∃ Cχ Cτ : ℝ, 0 < Cχ ∧ 0 < Cτ ∧ ∀ r R : ℝ, (hr : 0 < r) → (hR : r < R) →
      ∃ χ : ℝ × GKEK.Phase d → ℝ,
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
        (∀ z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0), χ z = 1) ∧
        tsupport χ ⊆ {z : ℝ × GKEK.Phase d | -R ^ 2 < z.1 ∧
          ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} ∧
        (∀ z, ‖GKEK.gradP χ z‖ ≤ Cχ / (R - r)) ∧
        (∀ z, |GKEK.kineticTransport χ z| ≤
          Cτ * ((R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2)) := by
  classical
  let Cχ : ℝ := 10 * eeTerminalCutoffSlope
  let Cτ : ℝ := 10 * eeTerminalCutoffSlope
  have hCχ : 0 < Cχ := by
    dsimp [Cχ]
    exact mul_pos (by norm_num) eeTerminalCutoffSlopeSpec.1
  have hCτ : 0 < Cτ := by
    dsimp [Cτ]
    exact mul_pos (by norm_num) eeTerminalCutoffSlopeSpec.1
  refine ⟨Cχ, Cτ, hCχ, hCτ, ?_⟩
  intro r R hr hR
  have hR0 : 0 < R := lt_trans hr hR
  obtain ⟨χ, hχsmooth, hχcompact, hχrange, hχone, hχsupport, rfl⟩ :=
    eeTerminalCutoffCandidateCore (d := d) R r hR0 hr hR
  refine ⟨eeTerminalCutoffCandidate R r, hχsmooth, hχcompact, hχrange, hχone,
    ?_, ?_, ?_⟩
  · intro z hz
    rcases hχsupport hz with ⟨ht, hq, hp⟩
    have hsR : (r + R) / 2 < R := by linarith
    have hsPos : 0 < (r + R) / 2 := by positivity
    have hsSq : ((r + R) / 2) ^ 2 < R ^ 2 := by
      nlinarith [sq_nonneg (R - r)]
    have hsCube : ((r + R) / 2) ^ 3 < R ^ 3 :=
      pow_lt_pow_left₀ hsR (by positivity) (by norm_num)
    exact ⟨by nlinarith, lt_trans hq hsCube, lt_trans hp hsR⟩
  · intro z
    have hb := eeTerminalCutoffCandidatePGradientBound hR0 hr hR z
    dsimp [Cχ]
    exact hb.trans (div_le_div_of_nonneg_right
      (by nlinarith [eeTerminalCutoffSlopeSpec.1.le]) (sub_nonneg.mpr hR.le))
  · intro z
    have hb := eeTerminalCutoffCandidateTransportBound hR0 hr hR z
    simpa [Cτ, ← inv_pow] using hb

private noncomputable def eeTerminalTimeBump (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 2) * Real.smoothTransition (2 - t)

private theorem eeTerminalTimeBumpSmooth :
    ContDiff ℝ ∞ eeTerminalTimeBump := by
  unfold eeTerminalTimeBump
  fun_prop

private theorem eeTerminalTimeBumpHasCompactSupport :
    HasCompactSupport eeTerminalTimeBump := by
  rw [hasCompactSupport_def]
  have hsupp : Function.support eeTerminalTimeBump ⊆ Set.Icc (-2 : ℝ) 2 := by
    intro t ht
    rw [Set.mem_Icc]
    have hne : eeTerminalTimeBump t ≠ 0 := Function.mem_support.mp ht
    have hleft : Real.smoothTransition (t + 2) ≠ 0 :=
      fun heq => hne (by simp [eeTerminalTimeBump, heq])
    have hright : Real.smoothTransition (2 - t) ≠ 0 :=
      fun heq => hne (by simp [eeTerminalTimeBump, heq])
    constructor
    · by_contra hnot
      have hle : t + 2 ≤ 0 := by linarith
      exact hleft (Real.smoothTransition.zero_of_nonpos hle)
    · by_contra hnot
      have hle : 2 - t ≤ 0 := by linarith
      exact hright (Real.smoothTransition.zero_of_nonpos hle)
  exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    (closure_minimal hsupp isClosed_Icc)

private noncomputable def eeTerminalPhaseBump {d : ℕ} (x : GKEK.Phase d) : ℝ :=
  eeTerminalRadialCutoff (d := d) 1 2 x.q *
    eeTerminalRadialCutoff (d := d) 1 2 x.p

private theorem eeTerminalPhaseBumpSmooth {d : ℕ} :
    ContDiff ℝ ∞ (eeTerminalPhaseBump (d := d)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => (e x).1) :=
    contDiff_fst.comp e.contDiff
  have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => (e x).2) :=
    contDiff_snd.comp e.contDiff
  change ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
    eeTerminalRadialCutoff (d := d) 1 2 (e x).1 *
      eeTerminalRadialCutoff (d := d) 1 2 (e x).2)
  exact ((eeTerminalRadialCutoffSmooth (d := d) (by norm_num) (by norm_num)).comp hq).mul
    ((eeTerminalRadialCutoffSmooth (d := d) (by norm_num) (by norm_num)).comp hp)

private theorem eeTerminalPhaseBumpHasCompactSupport {d : ℕ} :
    HasCompactSupport (eeTerminalPhaseBump (d := d)) := by
  rw [hasCompactSupport_def]
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let K : Set (GKEK.Pos d × GKEK.Pos d) :=
    Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 2
  let C : Set (GKEK.Phase d) := e.symm '' K
  have hB : IsCompact (Metric.closedBall (0 : GKEK.Pos d) (2 : ℝ)) :=
    isCompact_closedBall 0 2
  have hK : IsCompact K := hB.prod hB
  have hC : IsCompact C := hK.image e.symm.continuous
  apply IsCompact.of_isClosed_subset hC (isClosed_tsupport _)
  apply closure_minimal ?_ hC.isClosed
  intro x hx
  have hne : eeTerminalPhaseBump (d := d) x ≠ 0 := Function.mem_support.mp hx
  have hprod : eeTerminalRadialCutoff (d := d) 1 2 x.q ≠ 0 ∧
      eeTerminalRadialCutoff (d := d) 1 2 x.p ≠ 0 := (mul_ne_zero_iff.mp hne)
  have hq : ‖x.q‖ ≤ 2 := by
    by_contra hnot
    have hge : 2 ≤ ‖x.q‖ := le_of_not_ge hnot
    exact hprod.1 (eeTerminalRadialCutoffZero (d := d) (a := 1) (b := 2)
      (by norm_num) hge)
  have hp : ‖x.p‖ ≤ 2 := by
    by_contra hnot
    have hge : 2 ≤ ‖x.p‖ := le_of_not_ge hnot
    exact hprod.2 (eeTerminalRadialCutoffZero (d := d) (a := 1) (b := 2)
      (by norm_num) hge)
  have he : e x = (x.q, x.p) := by ext <;> rfl
  change x ∈ C
  refine ⟨e x, ?_, by simp⟩
  rw [he]
  simp [K, Metric.mem_closedBall, dist_zero_right, hq, hp]

private noncomputable def eeTerminalRawKernel {d : ℕ}
    (z : ℝ × GKEK.Phase d) : ℝ := eeTerminalTimeBump z.1 * eeTerminalPhaseBump z.2

private theorem eeTerminalRawKernelSmooth {d : ℕ} :
    ContDiff ℝ ∞ (eeTerminalRawKernel (d := d)) := by
  exact eeTerminalTimeBumpSmooth.comp contDiff_fst |>.mul
    (eeTerminalPhaseBumpSmooth.comp contDiff_snd)

private theorem eeTerminalRawKernelHasCompactSupport {d : ℕ} :
    HasCompactSupport (eeTerminalRawKernel (d := d)) := by
  rw [hasCompactSupport_def]
  have hK : IsCompact ((tsupport eeTerminalTimeBump : Set ℝ) ×ˢ
      (tsupport (eeTerminalPhaseBump (d := d)) : Set (GKEK.Phase d))) :=
    eeTerminalTimeBumpHasCompactSupport.prod (eeTerminalPhaseBumpHasCompactSupport (d := d))
  apply IsCompact.of_isClosed_subset hK (isClosed_tsupport _)
  apply closure_minimal ?_ hK.isClosed
  intro z hz
  have hne : eeTerminalRawKernel (d := d) z ≠ 0 := Function.mem_support.mp hz
  have ht : z.1 ∈ tsupport eeTerminalTimeBump := by
    apply subset_closure
    apply Function.mem_support.mpr
    intro hzero
    exact hne (by simp [eeTerminalRawKernel, hzero])
  have hx : z.2 ∈ tsupport eeTerminalPhaseBump := by
    apply subset_closure
    apply Function.mem_support.mpr
    intro hzero
    exact hne (by simp [eeTerminalRawKernel, hzero])
  exact ⟨ht, hx⟩

private theorem eeTerminalRawKernelRange {d : ℕ} (z : ℝ × GKEK.Phase d) :
    0 ≤ eeTerminalRawKernel (d := d) z := by
  exact mul_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (mul_nonneg (eeTerminalRadialCutoffRange (a := 1) (b := 2) _).1
      (eeTerminalRadialCutoffRange (a := 1) (b := 2) _).1)

private theorem eeTerminalRawKernelAtZero {d : ℕ} :
    eeTerminalRawKernel (d := d) (0 : ℝ × GKEK.Phase d) = 1 := by
  have hq0 : GKEK.Phase.q (0 : GKEK.Phase d) = 0 := by simp [GKEK.Phase.q]
  have hp0 : GKEK.Phase.p (0 : GKEK.Phase d) = 0 := by simp [GKEK.Phase.p]
  have hq : eeTerminalRadialCutoff (d := d) 1 2 (0 : GKEK.Pos d) = 1 :=
    eeTerminalRadialCutoffEqOne (by norm_num) (by simp)
  have ht : eeTerminalTimeBump 0 = 1 := by
    simp [eeTerminalTimeBump, Real.smoothTransition.one_of_one_le]
  simp [eeTerminalRawKernel, eeTerminalPhaseBump, hq0, hp0, hq, ht]

private noncomputable def eeTerminalUnitKernel {d : ℕ} :
    ℝ × GKEK.Phase d → ℝ := fun z =>
      (∫ w, eeTerminalRawKernel (d := d) w ∂volume)⁻¹ * eeTerminalRawKernel z

private theorem eeTerminalUnitKernelData {d : ℕ} :
    ContDiff ℝ ∞ (eeTerminalUnitKernel (d := d)) ∧
      HasCompactSupport (eeTerminalUnitKernel (d := d)) ∧
      (∀ z, 0 ≤ eeTerminalUnitKernel (d := d) z) ∧
      ∫ z, eeTerminalUnitKernel (d := d) z ∂volume = 1 := by
  have hrawCont : Continuous (eeTerminalRawKernel (d := d)) :=
    eeTerminalRawKernelSmooth.continuous
  have hmassPos : 0 < ∫ z, eeTerminalRawKernel (d := d) z ∂volume := by
    exact hrawCont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      eeTerminalRawKernelHasCompactSupport (fun z => eeTerminalRawKernelRange z)
      (by rw [eeTerminalRawKernelAtZero]; norm_num)
  have hrawInt : Integrable (eeTerminalRawKernel (d := d)) volume :=
    hrawCont.integrable_of_hasCompactSupport eeTerminalRawKernelHasCompactSupport
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun z =>
      (∫ w, eeTerminalRawKernel (d := d) w ∂volume)⁻¹ * eeTerminalRawKernel z)
    simpa [mul_comm] using eeTerminalRawKernelSmooth.smul_const
      ((∫ w, eeTerminalRawKernel (d := d) w ∂volume)⁻¹)
  · rw [hasCompactSupport_def]
    exact IsCompact.of_isClosed_subset eeTerminalRawKernelHasCompactSupport
      (isClosed_tsupport _) (by
        change tsupport (fun z : ℝ × GKEK.Phase d =>
          (∫ w, eeTerminalRawKernel (d := d) w ∂volume)⁻¹ *
            eeTerminalRawKernel z) ⊆ tsupport (eeTerminalRawKernel (d := d))
        exact tsupport_mul_subset_right)
  · intro z
    dsimp [eeTerminalUnitKernel]
    exact mul_nonneg (inv_nonneg.mpr hmassPos.le) (eeTerminalRawKernelRange z)
  · dsimp [eeTerminalUnitKernel]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (ne_of_gt hmassPos)

private theorem eeTerminalOpenCylinderIsOpen {d : ℕ} (R : ℝ) (hR : 0 < R) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => ‖(e z.2).1‖)
    exact continuous_norm.comp (continuous_fst.comp (e.continuous.comp continuous_snd))
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => ‖(e z.2).2‖)
    exact continuous_norm.comp (continuous_snd.comp (e.continuous.comp continuous_snd))
  have hOpen : IsOpen {z : ℝ × GKEK.Phase d |
      -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hOpen

set_option linter.style.haveILetI false in
private theorem eeTerminalLocallyIntegrableCoordinate {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) (i : Fin d) :
    LocallyIntegrableOn (fun z => g z i) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hmem := hg K hK hKU
  have hfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instEETerminalUniqueFiniteMeasureOnCompact :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hfinite⟩
  have hcoord : MemLp (fun z => g z i) 2 (volume.restrict K) := by
    change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (g z))
      2 (volume.restrict K)
    exact hmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hcoord.integrable (by norm_num)

private theorem eeTerminalWeakGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₁)
    (h₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  have hcoord (g : ℝ × GKEK.Phase d → GKEK.Pos d)
      (hg : GKEK.HasWeakMomentumGradientSpacetimeOn U f g) (i : Fin d) :
      LocallyIntegrableOn (fun z => g z i) U volume :=
    eeTerminalLocallyIntegrableCoordinate hU g hg.2.2.2.1 i
  have hzero (i : Fin d) : ∀ᵐ z ∂volume, z ∈ U → g₁ z i - g₂ z i = 0 := by
    have hloc : LocallyIntegrableOn (fun z => g₁ z i - g₂ z i) U volume :=
      (hcoord g₁ h₁ i).sub (hcoord g₂ h₂ i)
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφsmooth hφcompact hφsupport
    have hφzero : ∀ z, z ∉ tsupport φ → φ z = 0 := by
      intro z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hprodInt (g : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hg : LocallyIntegrableOn (fun z => g z i) U volume) :
        Integrable (fun z => g z i * φ z) volume := by
      have hlocprod : LocallyIntegrableOn (fun z => g z i * φ z) U volume :=
        hg.mul_continuousOn hφsmooth.continuous.continuousOn hU.isLocallyClosed
      have hprodK : IntegrableOn (fun z => g z i * φ z) (tsupport φ) volume :=
        hlocprod.integrableOn_compact_subset hφsupport hφcompact
      have hsupp : Function.support (fun z => g z i * φ z) ⊆ tsupport φ := by
        intro z hz
        apply subset_tsupport φ
        apply Function.mem_support.mpr
        intro hzero
        apply hz
        simp [hzero]
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
    have hInt₁ := hprodInt g₁ (hcoord g₁ h₁ i)
    have hInt₂ := hprodInt g₂ (hcoord g₂ h₂ i)
    have htest : GKEK.IsSmoothCompactTimePhaseTest φ := ⟨hφsmooth, hφcompact⟩
    have heq₁ := h₁.2.2.2.2 φ htest hφsupport i
    have heq₂ := h₂.2.2.2.2 φ htest hφsupport i
    have hsetEq : (∫ z in U, g₁ z i * φ z ∂volume) =
        ∫ z in U, g₂ z i * φ z ∂volume := by
      linarith
    have hwhole₁ : (∫ z in U, g₁ z i * φ z ∂volume) =
        ∫ z, g₁ z i * φ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hφzero z (fun hs => hz (hφsupport hs))]
    have hwhole₂ : (∫ z in U, g₂ z i * φ z ∂volume) =
        ∫ z, g₂ z i * φ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hφzero z (fun hs => hz (hφsupport hs))]
    have hwholeEq : (∫ z, g₁ z i * φ z ∂volume) =
        ∫ z, g₂ z i * φ z ∂volume := by
      calc
        _ = ∫ z in U, g₁ z i * φ z ∂volume := hwhole₁.symm
        _ = ∫ z in U, g₂ z i * φ z ∂volume := hsetEq
        _ = ∫ z, g₂ z i * φ z ∂volume := hwhole₂
    have hφInt₁ : Integrable (fun z => φ z * g₁ z i) volume := by
      simpa [mul_comm] using hInt₁
    have hφInt₂ : Integrable (fun z => φ z * g₂ z i) volume := by
      simpa [mul_comm] using hInt₂
    change ∫ z, φ z * (g₁ z i - g₂ z i) ∂volume = 0
    rw [show (fun z => φ z * (g₁ z i - g₂ z i)) =
      (fun z => φ z * g₁ z i - φ z * g₂ z i) by funext z; ring]
    rw [integral_sub hφInt₁ hφInt₂]
    have hwholeEq' := congrArg id hwholeEq
    simpa [mul_comm] using sub_eq_zero.mpr hwholeEq'
  have hcoordAE : ∀ i : Fin d, ∀ᵐ z ∂volume, z ∈ U → g₁ z i = g₂ z i := by
    intro i
    filter_upwards [hzero i] with z hz hzU
    have h := hz hzU
    linarith
  have hall : ∀ᵐ z ∂volume, ∀ i : Fin d, z ∈ U → g₁ z i = g₂ z i :=
    ae_all_iff.2 hcoordAE
  apply (ae_restrict_iff' hU.measurableSet).2
  filter_upwards [hall] with z hz hzU
  ext i
  exact hz i hzU

private theorem eeTerminalInvMulMeasurePreserving {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    MeasurePreserving (fun a : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) volume volume := by
  let T : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun a =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  have hT : Measurable T := by
    dsimp [T]
    fun_prop [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  refine ⟨hT, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hT hs]
  let k : (ℝ × GKEK.Phase d) → ℝ≥0∞ := s.indicator fun _ => (1 : ℝ≥0∞)
  have hk : Measurable k := measurable_const.indicator hs
  have hgroup := GKEK.Internal.Regularity.group
    (a := (0, GKEK.Phase.mk 0 0)) k (fun _ => (1 : ℝ≥0∞)) hk measurable_const
    (fun _ => (0 : ℝ)) (contDiff_const :
      ContDiff ℝ (2 : ℕ∞ω) (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)))
  rcases hgroup with ⟨_, ⟨_, hright⟩, _⟩
  have h := hright z
  calc
    volume (T ⁻¹' s) = ∫⁻ a, k (T a) ∂volume := by
      simpa [T, k] using
        (lintegral_indicator_const_comp hT hs (1 : ℝ≥0∞)).symm
    _ = ∫⁻ a, k a ∂volume := h
    _ = volume s := by
      convert (lintegral_indicator_one (μ := volume) hs) using 1

private theorem eeTerminalMollifiedFluxCongr {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : MeasurableSet U)
    (g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hgrad : g₁ =ᵐ[volume.restrict U] g₂)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (ρδ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    (∫ a, ρδ a • (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
      A (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
        (g₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) else 0) ∂volume) =
    (∫ a, ρδ a • (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
      A (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
        (g₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) else 0) ∂volume) := by
  let F₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun x =>
    if x ∈ U then A x (g₁ x) else 0
  let F₂ : ℝ × GKEK.Phase d → GKEK.Pos d := fun x =>
    if x ∈ U then A x (g₂ x) else 0
  have hgrad' : ∀ᵐ x ∂volume, x ∈ U → g₁ x = g₂ x :=
    (ae_restrict_iff' hU).1 hgrad
  have hF : F₁ =ᵐ[volume] F₂ := by
    filter_upwards [hgrad'] with x hx
    by_cases hxu : x ∈ U
    · simp [F₁, F₂, hxu, hx hxu]
    · simp [F₁, F₂, hxu]
  have hcomp : F₁ ∘ (fun a => GKEK.kolmogorovMul
        (GKEK.kolmogorovInv a) z) =ᵐ[volume]
      F₂ ∘ (fun a => GKEK.kolmogorovMul
        (GKEK.kolmogorovInv a) z) :=
    (eeTerminalInvMulMeasurePreserving z).quasiMeasurePreserving.ae hF
  apply integral_congr_ae
  filter_upwards [hcomp] with a ha
  simp only [Function.comp_apply] at ha
  simp [F₁, F₂, ha]

private theorem eeTerminalMollifiedLowerCongr {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : MeasurableSet U)
    (g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hgrad : g₁ =ᵐ[volume.restrict U] g₂)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S ρδ : ℝ × GKEK.Phase d → ℝ)
    (z : ℝ × GKEK.Phase d) :
    (∫ a, (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
      inner ℝ (B (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z))
        (g₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) +
        S (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) else 0) * ρδ a ∂volume) =
    (∫ a, (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
      inner ℝ (B (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z))
        (g₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) +
        S (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) else 0) * ρδ a ∂volume) := by
  let H₁ : ℝ × GKEK.Phase d → ℝ := fun x =>
    if x ∈ U then inner ℝ (B x) (g₁ x) + S x else 0
  let H₂ : ℝ × GKEK.Phase d → ℝ := fun x =>
    if x ∈ U then inner ℝ (B x) (g₂ x) + S x else 0
  have hgrad' : ∀ᵐ x ∂volume, x ∈ U → g₁ x = g₂ x :=
    (ae_restrict_iff' hU).1 hgrad
  have hH : H₁ =ᵐ[volume] H₂ := by
    filter_upwards [hgrad'] with x hx
    by_cases hxu : x ∈ U
    · simp [H₁, H₂, hxu, hx hxu]
    · simp [H₁, H₂, hxu]
  have hcomp : H₁ ∘ (fun a => GKEK.kolmogorovMul
        (GKEK.kolmogorovInv a) z) =ᵐ[volume]
      H₂ ∘ (fun a => GKEK.kolmogorovMul
        (GKEK.kolmogorovInv a) z) :=
    (eeTerminalInvMulMeasurePreserving z).quasiMeasurePreserving.ae hH
  apply integral_congr_ae
  filter_upwards [hcomp] with a ha
  simpa [H₁, H₂, Function.comp_apply] using congrArg (fun x : ℝ => x * ρδ a) ha

private noncomputable def eeTerminalTaper (σ t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t + 2 * σ) / σ)

private theorem eeTerminalTaperData {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ ∞ (eeTerminalTaper σ) ∧ Antitone (eeTerminalTaper σ) ∧
      (∀ t, 0 ≤ eeTerminalTaper σ t ∧ eeTerminalTaper σ t ≤ 1) ∧
      (∀ t, t ≤ -2 * σ → eeTerminalTaper σ t = 1) ∧
      (∀ t, -σ ≤ t → eeTerminalTaper σ t = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold eeTerminalTaper
    have hσne : σ ≠ 0 := ne_of_gt hσ
    fun_prop
  · intro x y hxy
    have harg : (x + 2 * σ) / σ ≤ (y + 2 * σ) / σ := by
      rw [div_le_div_iff_of_pos_right hσ]
      linarith
    have hmono := Real.smoothTransition.monotone harg
    dsimp [eeTerminalTaper]
    linarith
  · intro t
    have h := Real.smoothTransition.nonneg ((t + 2 * σ) / σ)
    have h' := Real.smoothTransition.le_one ((t + 2 * σ) / σ)
    dsimp [eeTerminalTaper]
    constructor <;> linarith
  · intro t ht
    have harg : (t + 2 * σ) / σ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact hσ.le
    simp [eeTerminalTaper, Real.smoothTransition.zero_of_nonpos harg]
  · intro t ht
    have harg : 1 ≤ (t + 2 * σ) / σ := by
      apply (le_div_iff₀ hσ).2
      linarith
    simp [eeTerminalTaper, Real.smoothTransition.one_of_one_le harg]

private theorem eeTerminalFDerivAffineApply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun y => g (L y + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => g (L y + a)) = g ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private def eeTerminalPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap
    ∘L A.prod B

private theorem eeTerminalPhasePairLinearApply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (x : GKEK.Pos d) :
    eeTerminalPhasePairLinear A B x = GKEK.Phase.mk (A x) (B x) := by
  rfl

private theorem eeTerminalPhaseMkAdd {d : ℕ}
    (q₁ p₁ q₂ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ =
      GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) := by
  apply WithLp.ofLp_injective 2
  ext i <;> simp [GKEK.Phase.mk]

private theorem eeTerminalTimeFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ z) :
    GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hdiff : DifferentiableAt ℝ φ (L z.1 + a) := by
    simpa [hpoint] using hφ
  have hfun : (fun t : ℝ => φ (t, z.2)) = fun t => φ (L t + a) := by
    funext t
    simp [L, a]
  rw [GKEK.dT, hfun]
  change deriv (fun t : ℝ => φ (L t + a)) z.1 = _
  rw [(fderiv_apply_one_eq_deriv (f := fun t : ℝ => φ (L t + a)) (x := z.1)).symm]
  rw [eeTerminalFDerivAffineApply φ L a z.1 1 hdiff]
  have hzero : GKEK.Phase.mk (0 : GKEK.Pos d) 0 = 0 := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp [GKEK.Phase.mk]
  rw [hpoint]
  have hLone : L 1 = (1, GKEK.Phase.mk 0 0) := by
    simp [L, hzero]
  rw [hLone]

private theorem eeTerminalQSliceFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hφ : DifferentiableAt ℝ φ (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun q' : GKEK.Pos d => φ (t, GKEK.Phase.mk q' p)) q e =
      fderiv ℝ φ (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Pos d := ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let B : GKEK.Pos d →L[ℝ] GKEK.Pos d := 0
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod (eeTerminalPhasePairLinear A B)
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk x p) := by
    apply Prod.ext
    · simp [L, a]
    · change eeTerminalPhasePairLinear A B x + GKEK.Phase.mk 0 p =
        GKEK.Phase.mk x p
      rw [eeTerminalPhasePairLinearApply]
      rw [eeTerminalPhaseMkAdd]
      simp [A, B]
  have hpoint : L q + a = (t, GKEK.Phase.mk q p) := hmap q
  have hcomp := eeTerminalFDerivAffineApply φ L a q e
    (by simpa [hpoint] using hφ)
  have hfun : (fun x : GKEK.Pos d => φ (t, GKEK.Phase.mk x p)) =
      fun x => φ (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  congr 2

private theorem eeTerminalPSliceFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hφ : DifferentiableAt ℝ φ (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun p' : GKEK.Pos d => φ (t, GKEK.Phase.mk q p')) p e =
      fderiv ℝ φ (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Pos d := 0
  let B : GKEK.Pos d →L[ℝ] GKEK.Pos d := ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod (eeTerminalPhasePairLinear A B)
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk q 0)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk q x) := by
    apply Prod.ext
    · simp [L, a]
    · change eeTerminalPhasePairLinear A B x + GKEK.Phase.mk q 0 =
        GKEK.Phase.mk q x
      rw [eeTerminalPhasePairLinearApply]
      rw [eeTerminalPhaseMkAdd]
      simp [A, B]
  have hpoint : L p + a = (t, GKEK.Phase.mk q p) := hmap p
  have hcomp := eeTerminalFDerivAffineApply φ L a p e
    (by simpa [hpoint] using hφ)
  have hfun : (fun x : GKEK.Pos d => φ (t, GKEK.Phase.mk q x)) =
      fun x => φ (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  congr 2

private theorem eeTerminalGradientCoordinate {d : ℕ}
    (φ : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  calc
    gradient φ x i = inner ℝ (gradient φ x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ φ x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem eeTerminalGradPCoordinate {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hφ : DifferentiableAt ℝ φ z) :
    GKEK.gradP φ z i =
      fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  rw [GKEK.gradP, eeTerminalGradientCoordinate]
  exact eeTerminalPSliceFDeriv φ z.1 z.2.q z.2.p
    (EuclideanSpace.single i 1) hφ

private theorem eeTerminalGradPContinuousOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContinuousOn (GKEK.gradP φ) U := by
  have hφderiv : ContinuousOn (fun z => fderiv ℝ φ z) U :=
    hφ.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hcoord (i : Fin d) :
      ContinuousOn (fun z => GKEK.gradP φ z i) U := by
    have hEval : ContinuousOn
        (fun z => fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) U :=
      hφderiv.clm_apply continuousOn_const
    exact hEval.congr (fun z hz =>
      eeTerminalGradPCoordinate φ z i
        (((hφ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)))
  have hcoords : ContinuousOn (fun z => fun i : Fin d => GKEK.gradP φ z i) U :=
    continuousOn_pi.mpr hcoord
  have hto : ContinuousOn
      (fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradP φ z i)) U :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_continuousOn hcoords
  have hEq : (fun z => GKEK.gradP φ z) =
      fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradP φ z i) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  change ContinuousOn (fun z => GKEK.gradP φ z) U
  rw [hEq]
  exact hto

private theorem eeTerminalTransportFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ z) :
    GKEK.kineticTransport φ z =
      fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) +
        ∑ i : Fin d, z.2.p i *
          fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
  rw [GKEK.kineticTransport, eeTerminalTimeFDeriv φ z hφ]
  have hcoord (i : Fin d) : GKEK.gradQ φ z i =
      fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    rw [GKEK.gradQ, eeTerminalGradientCoordinate]
    exact eeTerminalQSliceFDeriv φ z.1 z.2.q z.2.p
      (EuclideanSpace.single i 1) hφ
  have hinner : inner ℝ z.2.p (GKEK.gradQ φ z) =
      ∑ i : Fin d, z.2.p i *
        fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    rw [PiLp.inner_apply]
    simp_rw [hcoord]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_comm]
  rw [hinner]

private theorem eeTerminalSmoothMulOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψsupport : tsupport ψ ⊆ U)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun z => ψ z * f z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ U
  · exact hψ.contDiffAt.mul ((hf z hz).contDiffAt (hU.mem_nhds hz))
  · have hnot : z ∉ tsupport ψ := fun hs => hz (hψsupport hs)
    have hneigh : (tsupport ψ)ᶜ ∈ 𝓝 z :=
      (isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds hnot
    have hev : (fun x => ψ x * f x) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [hneigh] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private theorem eeTerminalIntegrableCompactSupport {d : ℕ}
    {K U : Set (ℝ × GKEK.Phase d)} (hK : IsCompact K) (hKU : K ⊆ U)
    {F : ℝ × GKEK.Phase d → ℝ} (hF : ContinuousOn F U)
    (hFsupp : tsupport F ⊆ K) : Integrable F volume := by
  have hFintOn : IntegrableOn F K volume :=
    (hF.mono hKU).integrableOn_compact hK
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hFintOn
  exact (subset_closure : Function.support F ⊆ tsupport F).trans hFsupp

set_option linter.style.haveILetI false in
private theorem eeTerminalIntegralFDerivZero {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (v : ℝ × GKEK.Phase d) :
    ∫ z, fderiv ℝ f z v ∂volume = 0 := by
  have hderivCont : Continuous (fun z => fderiv ℝ f z v) := by
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderivInt : Integrable (fun z => fderiv ℝ f z v) volume :=
    hderivCont.integrable_of_hasCompactSupport (hcompact.fderiv_apply ℝ v)
  have hfInt : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hcompact
  have hconstDerivInt : Integrable
      (fun z => fderiv ℝ (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) z v * f z) volume := by
    have hzero : (fun z =>
        fderiv ℝ (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) z v * f z) = fun _ => 0 := by
      funext z
      simp
    rw [hzero]
    exact integrable_zero (ℝ × GKEK.Phase d) ℝ volume
  have hconstInt : Integrable
      (fun z => (1 : ℝ) * f z) volume := by simpa using hfInt
  letI instKrPropEETerminalTestVolumeHaar :
      Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hconstDerivInt (by simpa using hderivInt) hconstInt
    (fun _ _ => differentiableAt_const (1 : ℝ))
    (fun z _ => hf.differentiable (by norm_num) z)
  simpa using hIBP

private theorem eeTerminalTransportMul {d : ℕ}
    (u v : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    GKEK.kineticTransport (fun w => u w * v w) z =
      u z * GKEK.kineticTransport v z + v z * GKEK.kineticTransport u z := by
  rw [eeTerminalTransportFDeriv (fun w => u w * v w) z (hu.mul hv),
    eeTerminalTransportFDeriv u z hu, eeTerminalTransportFDeriv v z hv]
  rw [fderiv_fun_mul hu hv]
  simp only [add_apply, smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

private def eeTerminalMomentumCoordinateCLM {d : ℕ} (i : Fin d) :
    (ℝ × GKEK.Phase d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (ContinuousLinearMap.snd ℝ ℝ (GKEK.Phase d)))

private theorem eeTerminalTransportContinuousOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (GKEK.kineticTransport f) U := by
  have hfderiv : ContinuousOn (fun z => fderiv ℝ f z) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  let tdir : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk 0 0)
  let qdir (i : Fin d) : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
  let T : ℝ × GKEK.Phase d → ℝ := fun z =>
    fderiv ℝ f z tdir + ∑ i : Fin d, z.2.p i * fderiv ℝ f z (qdir i)
  have htime : ContinuousOn (fun z => fderiv ℝ f z tdir) U :=
    hfderiv.clm_apply continuousOn_const
  have hmomentum (i : Fin d) :
      ContinuousOn (fun z => fderiv ℝ f z (qdir i)) U :=
    hfderiv.clm_apply continuousOn_const
  have hp (i : Fin d) : ContinuousOn (fun z => z.2.p i) U := by
    have hfun : (fun z : ℝ × GKEK.Phase d => z.2.p i) =
        eeTerminalMomentumCoordinateCLM i := by
      funext z
      rfl
    rw [hfun]
    exact (eeTerminalMomentumCoordinateCLM i).continuous.continuousOn
  have hTcont : ContinuousOn T U := by
    unfold T
    exact htime.add (continuousOn_finsetSum Finset.univ fun i _ =>
      (hp i).mul (hmomentum i))
  have hEq : EqOn T (GKEK.kineticTransport f) U := by
    intro z hz
    have hcontAt : ContDiffAt ℝ ∞ f z :=
      (hf z hz).contDiffAt (hU.mem_nhds hz)
    have hdiff : DifferentiableAt ℝ f z := hcontAt.differentiableAt (by norm_num)
    simpa [tdir, qdir] using (eeTerminalTransportFDeriv f z hdiff).symm
  exact hTcont.congr hEq.symm

private theorem eeTerminalMomentumCoordinateFDerivZero {d : ℕ}
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    fderiv ℝ (eeTerminalMomentumCoordinateCLM i) z
      (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) = 0 := by
  rw [(eeTerminalMomentumCoordinateCLM i).isBoundedLinearMap.fderiv]
  change (EuclideanSpace.proj (𝕜 := ℝ) i)
      ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
        ((ContinuousLinearMap.snd ℝ ℝ (GKEK.Phase d))
          (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0))) = 0
  simp [GKEK.Phase.mk]

private theorem eeTerminalTransportIntegralZero {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) :
    ∫ z, GKEK.kineticTransport f z ∂volume = 0 := by
  let tdir : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk 0 0)
  let qdir (i : Fin d) : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
  have htimeCont : Continuous (fun z => fderiv ℝ f z tdir) := by
    exact (hf.continuous_fderiv (n := ∞) (by simp)).clm_apply continuous_const
  have htimeInt : Integrable (fun z => fderiv ℝ f z tdir) volume :=
    htimeCont.integrable_of_hasCompactSupport (hcompact.fderiv_apply ℝ tdir)
  have htimeZero := eeTerminalIntegralFDerivZero f hf hcompact tdir
  have hcoordFun (i : Fin d) :
      (fun z : ℝ × GKEK.Phase d => z.2.p i) = eeTerminalMomentumCoordinateCLM i := by
    funext z
    simp [eeTerminalMomentumCoordinateCLM, GKEK.Phase.p]
  have htermInt (i : Fin d) :
      Integrable (fun z => z.2.p i * fderiv ℝ f z (qdir i)) volume := by
    have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p i) := by
      rw [hcoordFun i]
      exact (eeTerminalMomentumCoordinateCLM i).continuous
    have hderivCont : Continuous (fun z => fderiv ℝ f z (qdir i)) := by
      exact (hf.continuous_fderiv (n := ∞) (by simp)).clm_apply continuous_const
    exact (hpcont.mul hderivCont).integrable_of_hasCompactSupport
      ((hcompact.fderiv_apply ℝ (qdir i)).mul_left)
  have htermZero (i : Fin d) :
      ∫ z, z.2.p i * fderiv ℝ f z (qdir i) ∂volume = 0 := by
    let P := eeTerminalMomentumCoordinateCLM i
    let k : ℝ × GKEK.Phase d → ℝ := fun z => P z * f z
    have hk : ContDiff ℝ ∞ k := by
      exact P.contDiff.mul hf
    have hkc : HasCompactSupport k := hcompact.mul_left
    have hzero := eeTerminalIntegralFDerivZero k hk hkc (qdir i)
    have hderiv (z : ℝ × GKEK.Phase d) :
        fderiv ℝ k z (qdir i) = z.2.p i * fderiv ℝ f z (qdir i) := by
      have hPdiff : DifferentiableAt ℝ (fun w => P w) z :=
        (P.contDiff.differentiable (n := ∞) (by norm_num)) z
      have hfdiff : DifferentiableAt ℝ f z :=
        (hf.differentiable (n := ∞) (by norm_num)) z
      rw [show k = fun w => P w * f w by rfl, fderiv_fun_mul
        hPdiff hfdiff]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [eeTerminalMomentumCoordinateFDerivZero i z]
      have hzP : z.2.p i = P z := congrFun (hcoordFun i) z
      rw [hzP]
      ring
    have hEq : (∫ z, fderiv ℝ k z (qdir i) ∂volume) =
        ∫ z, z.2.p i * fderiv ℝ f z (qdir i) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact hderiv z
    rw [hEq] at hzero
    exact hzero
  have hsumInt : Integrable
      (fun z => ∑ i : Fin d, z.2.p i * fderiv ℝ f z (qdir i)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => htermInt i)
  have hrepr (z : ℝ × GKEK.Phase d) :
      GKEK.kineticTransport f z =
        fderiv ℝ f z tdir + ∑ i : Fin d, z.2.p i * fderiv ℝ f z (qdir i) := by
    simpa [tdir, qdir] using
      (eeTerminalTransportFDeriv f z (hf.differentiable (by norm_num) z))
  calc
    ∫ z, GKEK.kineticTransport f z ∂volume =
        ∫ z, (fderiv ℝ f z tdir +
          ∑ i : Fin d, z.2.p i * fderiv ℝ f z (qdir i)) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact hrepr z
    _ = (∫ z, fderiv ℝ f z tdir ∂volume) +
        ∫ z, ∑ i : Fin d, z.2.p i * fderiv ℝ f z (qdir i) ∂volume :=
      integral_add htimeInt hsumInt
    _ = 0 := by
      rw [integral_finsetSum Finset.univ (fun i _ => htermInt i)]
      simp [htimeZero, htermZero]

private theorem eeTerminalTransportTSupport {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    tsupport (GKEK.kineticTransport f) ⊆ tsupport f := by
  change closure (Function.support (GKEK.kineticTransport f)) ⊆ tsupport f
  apply closure_minimal ?_ (isClosed_tsupport (f := f))
  intro z hz
  by_contra hnot
  have hzero (v : ℝ × GKEK.Phase d) : fderiv ℝ f z v = 0 := by
    have hznot : z ∉ tsupport (fun x : ℝ × GKEK.Phase d => fderiv ℝ f x v) := by
      intro hv
      exact hnot ((tsupport_fderiv_apply_subset ℝ v) hv)
    exact image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ f x v) hznot
  have hrepr := eeTerminalTransportFDeriv f z
    ((hf.differentiable (n := ∞) (by norm_num)) z)
  have hne : GKEK.kineticTransport f z ≠ 0 := Function.mem_support.mp hz
  rw [hrepr] at hne
  simp [hzero] at hne


-- The target contains nested convolution integrals and dependent measure subtypes.
set_option maxHeartbeats 400000 in
-- These nested integrals exceed the default heartbeat budget during elaboration.
set_option linter.style.longLine false in
/-- The terminal test step in the proof of the kinetic energy estimate. -/
theorem energyTerminalTest {d : ℕ} (lam Λ : ℝ) : ∃ Cχ Cτ : ℝ, 0 < Cχ ∧ 0 < Cτ ∧ ∀ r R : ℝ, (hr : 0 < r) → (hR : r < R) → ∃ χ : ℝ × GKEK.Phase d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0), χ z = 1) ∧ tsupport χ ⊆ {z : ℝ × GKEK.Phase d | -R ^ 2 < z.1 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} ∧ (∀ z, ‖GKEK.gradP χ z‖ ≤ Cχ / (R - r)) ∧ (∀ z, |GKEK.kineticTransport χ z| ≤ Cτ * ((R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2)) ∧ ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ) (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) (hf : GKEK.IsKineticCylinderH R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0) f) (hsub : GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)) A B S f) (hnonneg : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)), 0 ≤ f z), let g : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hsub; ∃ m : Measure {z : ℝ × GKEK.Phase d // z ∈ GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)}, GKEK.WeakSubsolutionWithGradient (GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)) A B S f g ∧ Measure.Regular m ∧ IsFiniteMeasureOnCompacts m ∧ (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0) → -∫ z in GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0), f z * GKEK.kineticTransport φ z ∂volume = -∫ z in GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0), inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume + ∫ z in GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0), (inner ℝ (B z) (g z) + S z) * φ z ∂volume - ∫ z : {z : ℝ × GKEK.Phase d // z ∈ GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)}, φ z.1 ∂m) ∧ ∀ σ : ℝ, 0 < σ → σ < R ^ 2 / 4 → ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ Antitone η ∧ (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧ (∀ t, t ≤ -2 * σ → η t = 1) ∧ (∀ t, -σ ≤ t → η t = 0) ∧ ∃ U' : Set (ℝ × GKEK.Phase d), IsOpen U' ∧ IsCompact (closure U') ∧ closure U' ⊆ GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0) ∧ let ψ : ℝ × GKEK.Phase d → ℝ := fun z => η z.1 * χ z; tsupport ψ ⊆ U' ∧ tsupport ψ ⊆ {z | -R ^ 2 < z.1 ∧ z.1 ≤ -σ ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} ∧ ∃ ρ : ℝ × GKEK.Phase d → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, 0 ≤ ρ z) ∧ ∫ z, ρ z ∂volume = 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, (hδ : 0 < δ) → δ < δ₀ → let ρδ : ℝ × GKEK.Phase d → ℝ := fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) * ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z); let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0) then f z else 0; let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if z ∈ GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0) then A z (g z) else 0; let G₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0) then inner ℝ (B z) (g z) + S z else 0; let fδ : ℝ × GKEK.Phase d → ℝ := fun z => ∫ z', f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume; let Fδ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ∫ z', ρδ z' • F₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume; let Gδ : ℝ × GKEK.Phase d → ℝ := fun z => ∫ z', G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume; let mδ : ℝ × GKEK.Phase d → ℝ := fun z => ∫ w : {w : ℝ × GKEK.Phase d // w ∈ GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)}, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m; let divFδ : ℝ × GKEK.Phase d → ℝ := fun z => ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d => Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1); ContDiffOn ℝ ∞ fδ U' ∧ ContDiffOn ℝ ∞ Fδ U' ∧ ContDiffOn ℝ ∞ Gδ U' ∧ ContDiffOn ℝ ∞ mδ U' ∧ (∀ z ∈ U', 0 ≤ fδ z ∧ 0 ≤ mδ z) ∧ (∀ z ∈ U', GKEK.kineticTransport fδ z = divFδ z + Gδ z - mδ z) ∧ -(1 / 2 : ℝ) * ∫ z in U', fδ z ^ 2 * GKEK.kineticTransport (fun w => ψ w ^ 2) z ∂volume ≤ -∫ z in U', ψ z ^ 2 * inner ℝ (Fδ z) (GKEK.gradP fδ z) ∂volume - 2 * ∫ z in U', ψ z * fδ z * inner ℝ (Fδ z) (GKEK.gradP ψ z) ∂volume + ∫ z in U', ψ z ^ 2 * fδ z * Gδ z ∂volume := by
  classical
  obtain ⟨Cχ, Cτ, hCχ, hCτ, hcut⟩ := energyTerminalCutoffWitness (d := d)
  refine ⟨Cχ, Cτ, hCχ, hCτ, ?_⟩
  intro r R hr hR
  obtain ⟨χ, hχsmooth, hχcompact, hχrange, hχone, hχsupport, hχgrad, hχtransport⟩ :=
    hcut r R hr hR
  refine ⟨χ, hχsmooth, hχcompact, hχrange, hχone, hχsupport,
    hχgrad, hχtransport, ?_⟩
  intro A B S f hcoef hf hsub hnonneg
  dsimp only
  let g : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hsub
  have hweak : GKEK.WeakSubsolutionWithGradient
      (GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0))
      A B S f g := Classical.choose_spec hsub
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)
  have hU : IsOpen U := by
    exact eeTerminalOpenCylinderIsOpen R (lt_trans hr hR)
  have hfH : f ∈ GKEK.HSpace U := ⟨g, hweak.1⟩
  obtain ⟨ρsmooth, ρcompact, ρnonneg, ρmass⟩ := eeTerminalUnitKernelData (d := d)
  let ρ : ℝ × GKEK.Phase d → ℝ := eeTerminalUnitKernel
  obtain ⟨g₀, m, hweak₀, hmregular, hmfinite, hequation₀, hsmall⟩ :=
    GKEK.Internal.Regularity.groupSmoothingLemma U hU lam Λ A B S f hcoef hfH hsub
      ρ ρsmooth ρcompact ρnonneg ρmass
  have hgAE : g₀ =ᵐ[volume.restrict U] g :=
    eeTerminalWeakGradientUnique hU hweak₀.1 hweak.1
  have hgradAE : ∀ᵐ z ∂volume, z ∈ U → g₀ z = g z :=
    (ae_restrict_iff' hU.measurableSet).1 hgAE
  have hflux {φ : ℝ × GKEK.Phase d → ℝ} :
      (∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume) =
        ∫ z in U, inner ℝ (A z (g₀ z)) (GKEK.gradP φ z) ∂volume := by
    apply setIntegral_congr_ae hU.measurableSet
    filter_upwards [hgradAE] with z hz hzU
    rw [hz hzU]
  have hlower {φ : ℝ × GKEK.Phase d → ℝ} :
      (∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume) =
        ∫ z in U, (inner ℝ (B z) (g₀ z) + S z) * φ z ∂volume := by
    apply setIntegral_congr_ae hU.measurableSet
    filter_upwards [hgradAE] with z hz hzU
    rw [hz hzU]
  refine ⟨m, hweak, hmregular, hmfinite, ?_, ?_⟩
  · intro φ hφ hφsupport
    rw [hflux, hlower]
    exact hequation₀ φ hφ hφsupport
  · intro σ hσ hσR
    let η : ℝ → ℝ := eeTerminalTaper σ
    rcases eeTerminalTaperData hσ with ⟨hηsmooth, hηanti, hηrange, hηone, hηzero⟩
    let ψ : ℝ × GKEK.Phase d → ℝ := fun z => η z.1 * χ z
    have hψsmooth : ContDiff ℝ ∞ ψ := by
      change ContDiff ℝ ∞ (fun z => η z.1 * χ z)
      exact (hηsmooth.comp contDiff_fst).mul hχsmooth
    have hψcompact : HasCompactSupport ψ := by
      rw [hasCompactSupport_def]
      apply hχcompact.of_isClosed_subset (isClosed_tsupport _)
      simpa only [ψ] using (tsupport_mul_subset_right
        (f := fun z : ℝ × GKEK.Phase d => η z.1) (g := χ))
    have hψχ : tsupport ψ ⊆ tsupport χ := by
      simpa only [ψ] using (tsupport_mul_subset_right
        (f := fun z : ℝ × GKEK.Phase d => η z.1) (g := χ))
    have hψtime : tsupport ψ ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ -σ} := by
      apply closure_minimal ?_ (isClosed_le continuous_fst continuous_const)
      intro z hz
      have hψnz : ψ z ≠ 0 := Function.mem_support.mp hz
      by_contra hnot
      have hηz : η z.1 = 0 := hηzero z.1 (le_of_not_ge hnot)
      exact hψnz (by simp [ψ, hηz])
    have hψtarget : tsupport ψ ⊆
        {z : ℝ × GKEK.Phase d | -R ^ 2 < z.1 ∧ z.1 ≤ -σ ∧
          ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} := by
      intro z hz
      rcases hχsupport (hψχ hz) with ⟨ht, hq, hp⟩
      exact ⟨ht, hψtime hz, hq, hp⟩
    have hψU : tsupport ψ ⊆ U := by
      intro z hz
      rcases hψtarget hz with ⟨ht, htime, hq, hp⟩
      have ht0 : z.1 < 0 := lt_of_le_of_lt htime (neg_lt_zero.mpr hσ)
      simpa [U, GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk] using ⟨ht, ht0, hq, hp⟩
    let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
    have hKcompact : IsCompact K := hψcompact
    have hKU : K ⊆ U := hψU
    obtain ⟨ε₁, hε₁, hε₁U⟩ := hKcompact.exists_cthickening_subset_open hU hKU
    obtain ⟨ε₂, hε₂, hε₂compact⟩ := hKcompact.exists_isCompact_cthickening
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    let U' : Set (ℝ × GKEK.Phase d) := Metric.thickening ε K
    have hU'open : IsOpen U' := by
      exact Metric.isOpen_thickening
    have hclosureThick : closure U' ⊆ Metric.cthickening ε K := by
      exact Metric.closure_thickening_subset_cthickening ε K
    have hclosureCompact : IsCompact (closure U') := by
      apply hε₂compact.of_isClosed_subset isClosed_closure
      exact hclosureThick.trans
        (Metric.cthickening_mono (min_le_right ε₁ ε₂) K)
    have hclosureU : closure U' ⊆ U := by
      exact hclosureThick.trans
        ((Metric.cthickening_mono (min_le_left ε₁ ε₂) K).trans hε₁U)
    have hKU' : K ⊆ U' := by
      simpa [U'] using Metric.self_subset_thickening hε K
    refine ⟨η, hηsmooth, hηanti, hηrange, hηone, hηzero,
      U', hU'open, hclosureCompact, hclosureU, ?_, hψtarget, ?_⟩
    · exact hKU'
    · refine ⟨ρ, ρsmooth, ρcompact, ρnonneg, ρmass, ?_⟩
      obtain ⟨δ₀, hδ₀, hsmallδ⟩ := hsmall U' hU'open hclosureCompact hclosureU
      refine ⟨δ₀, hδ₀, ?_⟩
      intro δ hδ hδlt
      have hdata := hsmallδ δ hδ hδlt
      rcases hdata with ⟨_hint, hfδsmooth, hFδ₀smooth, hGδ₀smooth,
        hmδsmooth, hmδnonneg, _hgrad, heqδ, _limf, _limg, _limF, _limG, hpos⟩
      let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
        Real.rpow δ (-(4 * (d : ℝ) + 2)) *
          ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
      let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then f z else 0
      let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
        if z ∈ U then A z (g z) else 0
      let G₀ : ℝ × GKEK.Phase d → ℝ := fun z =>
        if z ∈ U then inner ℝ (B z) (g z) + S z else 0
      let F₀M : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
        if z ∈ U then A z (g₀ z) else 0
      let G₀M : ℝ × GKEK.Phase d → ℝ := fun z =>
        if z ∈ U then inner ℝ (B z) (g₀ z) + S z else 0
      let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
        ∫ z', f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
      let Fδ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
        ∫ z', ρδ z' • F₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
      let Gδ : ℝ × GKEK.Phase d → ℝ := fun z =>
        ∫ z', G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
      let FδM : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
        ∫ z', ρδ z' • F₀M (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
      let GδM : ℝ × GKEK.Phase d → ℝ := fun z =>
        ∫ z', G₀M (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
      let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
        ∫ w : {w : ℝ × GKEK.Phase d // w ∈ U},
          ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m
      let divFδ : ℝ × GKEK.Phase d → ℝ := fun z =>
        ∑ i : Fin d,
          fderiv ℝ (fun p : GKEK.Pos d => Fδ (z.1, GKEK.Phase.mk z.2.q p) i)
            z.2.p (EuclideanSpace.single i 1)
      let divFδM : ℝ × GKEK.Phase d → ℝ := fun z =>
        ∑ i : Fin d,
          fderiv ℝ (fun p : GKEK.Pos d => FδM (z.1, GKEK.Phase.mk z.2.q p) i)
            z.2.p (EuclideanSpace.single i 1)
      have hUQ : U ⊆
          GKEK.kineticCylinder (d := d) R (lt_trans hr hR)
            (0, GKEK.Phase.mk (d := d) 0 0) := by
        intro z hz
        have hz' : -R ^ 2 < z.1 ∧ z.1 < 0 ∧
            ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R := by
          simpa [U, GKEK.kineticOpenCylinder, GKEK.Phase.q,
            GKEK.Phase.p, GKEK.Phase.mk] using hz
        dsimp only [GKEK.kineticCylinder]
        simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using
          ⟨hz'.1, hz'.2.1.le, hz'.2.2.1, hz'.2.2.2⟩
      have hnonnegU : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z := by
        exact hnonneg.filter_mono
          (MeasureTheory.ae_mono (Measure.restrict_mono hUQ (le_refl volume)))
      have hFδEq : FδM = Fδ := by
        funext z
        simpa [FδM, Fδ, F₀M, F₀, ρδ, U] using
          eeTerminalMollifiedFluxCongr U hU.measurableSet g₀ g hgAE A ρδ z
      have hGδEq : GδM = Gδ := by
        funext z
        simpa [GδM, Gδ, G₀M, G₀, ρδ, U] using
          eeTerminalMollifiedLowerCongr U hU.measurableSet g₀ g hgAE B S ρδ z
      have hfδsmooth' : ContDiffOn ℝ ∞ fδ U' := by
        change ContDiffOn ℝ ∞ fδ U' at hfδsmooth
        exact hfδsmooth
      have hFδsmooth : ContDiffOn ℝ ∞ Fδ U' := by
        change ContDiffOn ℝ ∞ FδM U' at hFδ₀smooth
        rw [← hFδEq]
        exact hFδ₀smooth
      have hGδsmooth : ContDiffOn ℝ ∞ Gδ U' := by
        change ContDiffOn ℝ ∞ GδM U' at hGδ₀smooth
        rw [← hGδEq]
        exact hGδ₀smooth
      have hmδsmooth' : ContDiffOn ℝ ∞ mδ U' := by
        change ContDiffOn ℝ ∞ mδ U' at hmδsmooth
        exact hmδsmooth
      have hmδnonneg' : ∀ z ∈ U', 0 ≤ mδ z := by
        change ∀ z ∈ U', 0 ≤ mδ z at hmδnonneg
        exact hmδnonneg
      have hfδnonneg : ∀ z ∈ U', 0 ≤ fδ z := hpos hnonnegU
      have hdivEq : divFδM = divFδ := by
        funext z
        simp [divFδM, divFδ, hFδEq]
      have heqTarget : ∀ z ∈ U',
          GKEK.kineticTransport fδ z = divFδ z + Gδ z - mδ z := by
        intro z hz
        calc
          GKEK.kineticTransport fδ z = divFδM z + GδM z - mδ z := by
            simpa [fδ, f₀, divFδM, FδM, F₀M, GδM, G₀M, mδ, ρδ, U] using heqδ z hz
          _ = divFδ z + Gδ z - mδ z := by rw [hdivEq, hGδEq]
      refine ⟨hfδsmooth', hFδsmooth, hGδsmooth, hmδsmooth',
        (fun z hz => ⟨hfδnonneg z hz, hmδnonneg' z hz⟩), heqTarget, ?_⟩
      let ψ2 : ℝ × GKEK.Phase d → ℝ := fun z => ψ z ^ 2
      let fδ2 : ℝ × GKEK.Phase d → ℝ := fun z => fδ z ^ 2
      let energyTest : ℝ × GKEK.Phase d → ℝ := fun z => ψ2 z * fδ2 z
      let energyFlux : ℝ × GKEK.Phase d → ℝ := fun z =>
        ψ2 z * fδ z * GKEK.kineticTransport fδ z
      let energyCutoff : ℝ × GKEK.Phase d → ℝ := fun z =>
        fδ2 z * GKEK.kineticTransport ψ2 z
      have hψ2smooth : ContDiff ℝ ∞ ψ2 := by
        dsimp [ψ2]
        fun_prop
      have hψ2support : tsupport ψ2 ⊆ K := by
        simpa [ψ2, K, pow_two] using
          (tsupport_mul_subset_right (f := ψ) (g := ψ))
      have hψ2U' : tsupport ψ2 ⊆ U' := hψ2support.trans hKU'
      have hfδ2On : ContDiffOn ℝ ∞ fδ2 U' := by
        simpa only [fδ2, pow_two] using hfδsmooth'.mul hfδsmooth'
      have hEnergySmooth : ContDiff ℝ ∞ energyTest := by
        change ContDiff ℝ ∞ (fun z => ψ2 z * fδ2 z)
        exact eeTerminalSmoothMulOn U' hU'open ψ2 hψ2smooth hψ2U' fδ2 hfδ2On
      have hEnergySupport : tsupport energyTest ⊆ K := by
        change tsupport (fun z => ψ2 z * fδ2 z) ⊆ K
        exact (tsupport_mul_subset_left (f := ψ2) (g := fδ2)).trans hψ2support
      have hEnergyCompact : HasCompactSupport energyTest := by
        rw [hasCompactSupport_def]
        exact hKcompact.of_isClosed_subset (isClosed_tsupport _) hEnergySupport
      have hTEsupport :
          tsupport (GKEK.kineticTransport energyTest) ⊆ K :=
        (eeTerminalTransportTSupport energyTest hEnergySmooth).trans hEnergySupport
      have hTEzero :=
        eeTerminalTransportIntegralZero energyTest hEnergySmooth hEnergyCompact
      have hTEzeroOutside : ∀ z, z ∉ U' →
          GKEK.kineticTransport energyTest z = 0 := by
        intro z hz
        apply image_eq_zero_of_notMem_tsupport
        intro hzsupp
        exact hz (hKU' (hTEsupport hzsupp))
      have hTEset :
          ∫ z in U', GKEK.kineticTransport energyTest z ∂volume = 0 := by
        calc
          ∫ z in U', GKEK.kineticTransport energyTest z ∂volume =
              ∫ z, GKEK.kineticTransport energyTest z ∂volume :=
            setIntegral_eq_integral_of_forall_compl_eq_zero hTEzeroOutside
          _ = 0 := hTEzero
      have hTψ2cont : ContinuousOn (GKEK.kineticTransport ψ2) U' :=
        eeTerminalTransportContinuousOn U' hU'open ψ2
          (hψ2smooth.contDiffOn.mono (subset_univ _))
      have hTψ2support : tsupport (GKEK.kineticTransport ψ2) ⊆ K :=
        (eeTerminalTransportTSupport ψ2 hψ2smooth).trans hψ2support
      have hTfδcont : ContinuousOn (GKEK.kineticTransport fδ) U' :=
        eeTerminalTransportContinuousOn U' hU'open fδ hfδsmooth'
      have hEnergyPoint (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
          GKEK.kineticTransport energyTest z =
            2 * energyFlux z + energyCutoff z := by
        have hψAt : DifferentiableAt ℝ ψ2 z :=
          hψ2smooth.differentiable (by norm_num) z
        have hfAt : DifferentiableAt ℝ fδ z :=
          ((hfδsmooth' z hz).contDiffAt (hU'open.mem_nhds hz)).differentiableAt
            (by norm_num)
        have hsq : GKEK.kineticTransport fδ2 z =
            2 * fδ z * GKEK.kineticTransport fδ z := by
          calc
            GKEK.kineticTransport fδ2 z =
                fδ z * GKEK.kineticTransport fδ z +
                  fδ z * GKEK.kineticTransport fδ z := by
              simpa [fδ2, pow_two] using
                (eeTerminalTransportMul fδ fδ z hfAt hfAt)
            _ = 2 * fδ z * GKEK.kineticTransport fδ z := by ring
        have hfδ2At : DifferentiableAt ℝ fδ2 z :=
          (((hfδ2On z hz).contDiffAt (hU'open.mem_nhds hz)).differentiableAt
            (by norm_num))
        calc
          GKEK.kineticTransport energyTest z =
              ψ2 z * GKEK.kineticTransport fδ2 z +
                fδ2 z * GKEK.kineticTransport ψ2 z := by
            simpa [energyTest] using
              (eeTerminalTransportMul ψ2 fδ2 z hψAt hfδ2At)
          _ = 2 * energyFlux z + energyCutoff z := by
            rw [hsq]
            dsimp [energyFlux, energyCutoff, fδ2]
            ring
      have hEnergyFluxCont : ContinuousOn energyFlux U' := by
        change ContinuousOn
          (fun z => ψ2 z * fδ z * GKEK.kineticTransport fδ z) U'
        exact (hψ2smooth.continuous.continuousOn.mul hfδsmooth'.continuousOn).mul
          hTfδcont
      have hEnergyFluxSupport : tsupport energyFlux ⊆ K := by
        change tsupport (fun z => ψ2 z * fδ z * GKEK.kineticTransport fδ z) ⊆ K
        exact (tsupport_mul_subset_left
          (f := fun z => ψ2 z * fδ z) (g := GKEK.kineticTransport fδ)).trans
          ((tsupport_mul_subset_left (f := ψ2) (g := fδ)).trans hψ2support)
      have hEnergyCutoffCont : ContinuousOn energyCutoff U' := by
        change ContinuousOn (fun z => fδ2 z * GKEK.kineticTransport ψ2 z) U'
        exact hfδ2On.continuousOn.mul hTψ2cont
      have hEnergyCutoffSupport : tsupport energyCutoff ⊆ K := by
        change tsupport (fun z => fδ2 z * GKEK.kineticTransport ψ2 z) ⊆ K
        exact (tsupport_mul_subset_right (f := fδ2)
          (g := GKEK.kineticTransport ψ2)).trans hTψ2support
      have hEnergyFluxInt : Integrable energyFlux volume :=
        eeTerminalIntegrableCompactSupport hKcompact hKU' hEnergyFluxCont
          hEnergyFluxSupport
      have hEnergyCutoffInt : Integrable energyCutoff volume :=
        eeTerminalIntegrableCompactSupport hKcompact hKU' hEnergyCutoffCont
          hEnergyCutoffSupport
      have hEnergyFluxRest : Integrable energyFlux (volume.restrict U') :=
        hEnergyFluxInt.mono_measure Measure.restrict_le_self
      have hEnergyCutoffRest : Integrable energyCutoff (volume.restrict U') :=
        hEnergyCutoffInt.mono_measure Measure.restrict_le_self
      have hEnergyIntEq :
          ∫ z in U', GKEK.kineticTransport energyTest z ∂volume =
            2 * (∫ z in U', energyFlux z ∂volume) +
              ∫ z in U', energyCutoff z ∂volume := by
        calc
          ∫ z in U', GKEK.kineticTransport energyTest z ∂volume =
              ∫ z in U', (2 * energyFlux z + energyCutoff z) ∂volume := by
            apply setIntegral_congr_ae hU'open.measurableSet
            filter_upwards [] with z hz
            exact hEnergyPoint z hz
          _ = 2 * (∫ z in U', energyFlux z ∂volume) +
              ∫ z in U', energyCutoff z ∂volume := by
            rw [integral_add (hEnergyFluxRest.const_mul 2) hEnergyCutoffRest]
            simp only [integral_const_mul]
      have hEnergyBalance :
          -(1 / 2 : ℝ) * (∫ z in U', energyCutoff z ∂volume) =
            ∫ z in U', energyFlux z ∂volume := by
        have hzero : 0 = 2 * (∫ z in U', energyFlux z ∂volume) +
            ∫ z in U', energyCutoff z ∂volume := by
          calc
            0 = ∫ z in U', GKEK.kineticTransport energyTest z ∂volume := hTEset.symm
            _ = _ := hEnergyIntEq
        linarith
      let divAlt : ℝ × GKEK.Phase d → ℝ := fun z =>
        GKEK.kineticTransport fδ z - Gδ z + mδ z
      have hdivAltEq : EqOn divAlt divFδ U' := by
        intro z hz
        dsimp [divAlt]
        have h := heqTarget z hz
        linarith
      have hdivCont : ContinuousOn divFδ U' :=
        ((hTfδcont.sub hGδsmooth.continuousOn).add hmδsmooth'.continuousOn).congr
          hdivAltEq.symm
      let divFlux : ℝ × GKEK.Phase d → ℝ := fun z =>
        ψ2 z * fδ z * divFδ z
      let lowerFlux : ℝ × GKEK.Phase d → ℝ := fun z =>
        ψ2 z * fδ z * Gδ z
      let defectFlux : ℝ × GKEK.Phase d → ℝ := fun z =>
        ψ2 z * fδ z * mδ z
      have hdivFluxCont : ContinuousOn divFlux U' := by
        change ContinuousOn (fun z => ψ2 z * fδ z * divFδ z) U'
        exact (hψ2smooth.continuous.continuousOn.mul hfδsmooth'.continuousOn).mul
          hdivCont
      have hlowerFluxCont : ContinuousOn lowerFlux U' := by
        change ContinuousOn (fun z => ψ2 z * fδ z * Gδ z) U'
        exact (hψ2smooth.continuous.continuousOn.mul hfδsmooth'.continuousOn).mul
          hGδsmooth.continuousOn
      have hdefectFluxCont : ContinuousOn defectFlux U' := by
        change ContinuousOn (fun z => ψ2 z * fδ z * mδ z) U'
        exact (hψ2smooth.continuous.continuousOn.mul hfδsmooth'.continuousOn).mul
          hmδsmooth'.continuousOn
      have hdivFluxSupport : tsupport divFlux ⊆ K := by
        change tsupport (fun z => ψ2 z * fδ z * divFδ z) ⊆ K
        exact (tsupport_mul_subset_left
          (f := fun z => ψ2 z * fδ z) (g := divFδ)).trans
          ((tsupport_mul_subset_left (f := ψ2) (g := fδ)).trans hψ2support)
      have hlowerFluxSupport : tsupport lowerFlux ⊆ K := by
        change tsupport (fun z => ψ2 z * fδ z * Gδ z) ⊆ K
        exact (tsupport_mul_subset_left
          (f := fun z => ψ2 z * fδ z) (g := Gδ)).trans
          ((tsupport_mul_subset_left (f := ψ2) (g := fδ)).trans hψ2support)
      have hdefectFluxSupport : tsupport defectFlux ⊆ K := by
        change tsupport (fun z => ψ2 z * fδ z * mδ z) ⊆ K
        exact (tsupport_mul_subset_left
          (f := fun z => ψ2 z * fδ z) (g := mδ)).trans
          ((tsupport_mul_subset_left (f := ψ2) (g := fδ)).trans hψ2support)
      have hdivFluxInt : Integrable divFlux volume :=
        eeTerminalIntegrableCompactSupport hKcompact hKU' hdivFluxCont hdivFluxSupport
      have hlowerFluxInt : Integrable lowerFlux volume :=
        eeTerminalIntegrableCompactSupport hKcompact hKU' hlowerFluxCont hlowerFluxSupport
      have hdefectFluxInt : Integrable defectFlux volume :=
        eeTerminalIntegrableCompactSupport hKcompact hKU' hdefectFluxCont hdefectFluxSupport
      have hdivFluxRest : Integrable divFlux (volume.restrict U') :=
        hdivFluxInt.mono_measure Measure.restrict_le_self
      have hlowerFluxRest : Integrable lowerFlux (volume.restrict U') :=
        hlowerFluxInt.mono_measure Measure.restrict_le_self
      have hdefectFluxRest : Integrable defectFlux (volume.restrict U') :=
        hdefectFluxInt.mono_measure Measure.restrict_le_self
      have hweightedEq :
          ∫ z in U', energyFlux z ∂volume =
            (∫ z in U', divFlux z ∂volume) +
              (∫ z in U', lowerFlux z ∂volume) -
                ∫ z in U', defectFlux z ∂volume := by
        calc
          ∫ z in U', energyFlux z ∂volume =
              ∫ z in U', (divFlux z + lowerFlux z - defectFlux z) ∂volume := by
            apply setIntegral_congr_ae hU'open.measurableSet
            filter_upwards [] with z hz
            dsimp [energyFlux, divFlux, lowerFlux, defectFlux]
            rw [heqTarget z hz]
            ring
          _ = _ := by
            have hsumRest : Integrable (fun z => divFlux z + lowerFlux z)
                (volume.restrict U') := hdivFluxRest.add hlowerFluxRest
            rw [integral_sub hsumRest hdefectFluxRest,
              integral_add hdivFluxRest hlowerFluxRest]
      have hdefectNonneg : 0 ≤ ∫ z in U', defectFlux z ∂volume := by
        apply setIntegral_nonneg hU'open.measurableSet
        intro z hz
        have hψ2nonneg : 0 ≤ ψ2 z := by dsimp [ψ2]; positivity
        exact mul_nonneg (mul_nonneg hψ2nonneg (hfδnonneg z hz))
          (hmδnonneg' z hz)
      have hweightedLe :
          ∫ z in U', energyFlux z ∂volume ≤
            (∫ z in U', divFlux z ∂volume) +
              ∫ z in U', lowerFlux z ∂volume := by
        rw [hweightedEq]
        linarith
      let H : ℝ × GKEK.Phase d → ℝ := fun z => ψ2 z * fδ z
      have hHsmooth : ContDiff ℝ ∞ H := by
        exact eeTerminalSmoothMulOn U' hU'open ψ2 hψ2smooth hψ2U' fδ hfδsmooth'
      have hHsupport : tsupport H ⊆ K := by
        change tsupport (fun z => ψ2 z * fδ z) ⊆ K
        exact (tsupport_mul_subset_left (f := ψ2) (g := fδ)).trans hψ2support
      have hHcompact : HasCompactSupport H := by
        rw [hasCompactSupport_def]
        exact hKcompact.of_isClosed_subset (isClosed_tsupport _) hHsupport
      let pdir (i : Fin d) : ℝ × GKEK.Phase d :=
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
      let Fcoord (i : Fin d) : ℝ × GKEK.Phase d → ℝ := fun z => Fδ z i
      let dFi (i : Fin d) : ℝ × GKEK.Phase d → ℝ := fun z =>
        fderiv ℝ (Fcoord i) z (pdir i)
      let dH (i : Fin d) : ℝ × GKEK.Phase d → ℝ := fun z =>
        fderiv ℝ H z (pdir i)
      have hFcoordOn (i : Fin d) : ContDiffOn ℝ ∞ (Fcoord i) U' := by
        let L : GKEK.Pos d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
        change ContDiffOn ℝ ∞ (fun z => L (Fδ z)) U'
        exact L.contDiff.comp_contDiffOn hFδsmooth
      have hdFiCont (i : Fin d) : ContinuousOn (dFi i) U' := by
        change ContinuousOn (fun z => fderiv ℝ (Fcoord i) z (pdir i)) U'
        exact (hFcoordOn i).continuousOn_fderiv_of_isOpen hU'open
          (by norm_num) |>.clm_apply continuousOn_const
      have hdHCont (i : Fin d) : Continuous (dH i) := by
        change Continuous (fun z => fderiv ℝ H z (pdir i))
        exact (hHsmooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hFcoordCont (i : Fin d) : ContinuousOn (Fcoord i) U' :=
        (hFcoordOn i).continuousOn
      have hFcoordDeriv (i : Fin d) (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
          dFi i z = fderiv ℝ (fun p : GKEK.Pos d => Fδ
            (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1) := by
        dsimp [dFi, Fcoord, pdir]
        exact (eeTerminalPSliceFDeriv (fun w => Fδ w i) z.1 z.2.q z.2.p
          (EuclideanSpace.single i 1)
          (((hFcoordOn i z hz).contDiffAt (hU'open.mem_nhds hz)).differentiableAt
            (by norm_num))).symm
      have hdivAsSum (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
          divFδ z = ∑ i : Fin d, dFi i z := by
        dsimp [divFδ]
        apply Finset.sum_congr rfl
        intro i hi
        exact (hFcoordDeriv i z hz).symm
      have hdHFormula (i : Fin d) (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
          dH i z = ψ2 z * GKEK.gradP fδ z i +
            2 * ψ z * fδ z * GKEK.gradP ψ z i := by
        have hψdiff : DifferentiableAt ℝ ψ z :=
          hψsmooth.differentiable (by norm_num) z
        have hψ2diff : DifferentiableAt ℝ ψ2 z :=
          (hψ2smooth.differentiable (by norm_num)) z
        have hfDiff : DifferentiableAt ℝ fδ z :=
          ((hfδsmooth' z hz).contDiffAt (hU'open.mem_nhds hz)).differentiableAt
            (by norm_num)
        have hψ2deriv : fderiv ℝ ψ2 z (pdir i) =
            2 * ψ z * fderiv ℝ ψ z (pdir i) := by
          have hpow : ψ2 = fun w => ψ w * ψ w := by
            funext w
            simp [ψ2, pow_two]
          rw [hpow, fderiv_fun_mul hψdiff hψdiff]
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring
        dsimp [dH, H]
        rw [fderiv_fun_mul hψ2diff hfDiff]
        simp only [add_apply, smul_apply, smul_eq_mul]
        rw [hψ2deriv]
        rw [eeTerminalGradPCoordinate fδ z i hfDiff,
          eeTerminalGradPCoordinate ψ z i hψdiff]
        ring
      have hterm1Cont (i : Fin d) :
          ContinuousOn (fun z => H z * dFi i z) U' :=
        hHsmooth.continuous.continuousOn.mul (hdFiCont i)
      have hterm2Cont (i : Fin d) :
          ContinuousOn (fun z => Fcoord i z * dH i z) U' :=
        (hFcoordCont i).mul (hdHCont i).continuousOn
      have hterm1Support (i : Fin d) :
          tsupport (fun z => H z * dFi i z) ⊆ K := by
        exact (tsupport_mul_subset_left (f := H) (g := dFi i)).trans hHsupport
      have hterm2Support (i : Fin d) :
          tsupport (fun z => Fcoord i z * dH i z) ⊆ K := by
        exact (tsupport_mul_subset_right (f := Fcoord i) (g := dH i)).trans
          ((tsupport_fderiv_apply_subset ℝ (pdir i)).trans hHsupport)
      have hterm1Int (i : Fin d) : Integrable (fun z => H z * dFi i z) volume :=
        eeTerminalIntegrableCompactSupport hKcompact hKU' (hterm1Cont i)
          (hterm1Support i)
      have hterm2Int (i : Fin d) : Integrable (fun z => Fcoord i z * dH i z) volume :=
        eeTerminalIntegrableCompactSupport hKcompact hKU' (hterm2Cont i)
          (hterm2Support i)
      have hterm1Rest (i : Fin d) :
          Integrable (fun z => H z * dFi i z) (volume.restrict U') :=
        (hterm1Int i).mono_measure Measure.restrict_le_self
      have hterm2Rest (i : Fin d) :
          Integrable (fun z => Fcoord i z * dH i z) (volume.restrict U') :=
        (hterm2Int i).mono_measure Measure.restrict_le_self
      have hIBPcoord (i : Fin d) :
          ∫ z in U', H z * dFi i z ∂volume =
            -∫ z in U', Fcoord i z * dH i z ∂volume := by
        let J : ℝ × GKEK.Phase d → ℝ := fun z => H z * Fcoord i z
        have hJsmooth : ContDiff ℝ ∞ J :=
          eeTerminalSmoothMulOn U' hU'open H hHsmooth
            (hHsupport.trans hKU') (Fcoord i) (hFcoordOn i)
        have hJsupport : tsupport J ⊆ K := by
          change tsupport (fun z => H z * Fcoord i z) ⊆ K
          exact (tsupport_mul_subset_left (f := H) (g := Fcoord i)).trans hHsupport
        have hJcompact : HasCompactSupport J := by
          rw [hasCompactSupport_def]
          exact hKcompact.of_isClosed_subset (isClosed_tsupport _) hJsupport
        have hJzero := eeTerminalIntegralFDerivZero J hJsmooth hJcompact (pdir i)
        have hJzeroSet :
            ∫ z in U', fderiv ℝ J z (pdir i) ∂volume = 0 := by
          have hsupport : tsupport (fun z => fderiv ℝ J z (pdir i)) ⊆ K :=
            (tsupport_fderiv_apply_subset ℝ (pdir i)).trans hJsupport
          have houtside : ∀ z, z ∉ U' → fderiv ℝ J z (pdir i) = 0 := by
            intro z hz
            exact image_eq_zero_of_notMem_tsupport (f :=
              fun w : ℝ × GKEK.Phase d => fderiv ℝ J w (pdir i)) (by
                intro hs
                exact hz (hKU' (hsupport hs)))
          calc
            ∫ z in U', fderiv ℝ J z (pdir i) ∂volume =
                ∫ z, fderiv ℝ J z (pdir i) ∂volume :=
              setIntegral_eq_integral_of_forall_compl_eq_zero houtside
            _ = 0 := hJzero
        have hJderiv (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
            fderiv ℝ J z (pdir i) = H z * dFi i z + Fcoord i z * dH i z := by
          have hHd : DifferentiableAt ℝ H z :=
            (hHsmooth.differentiable (by norm_num)) z
          have hFd : DifferentiableAt ℝ (Fcoord i) z :=
            ((hFcoordOn i z hz).contDiffAt (hU'open.mem_nhds hz)).differentiableAt
              (by norm_num)
          dsimp [J, dFi, dH]
          rw [fderiv_fun_mul hHd hFd]
          simp only [add_apply, smul_apply, smul_eq_mul]
        have hsetEq :
            ∫ z in U', fderiv ℝ J z (pdir i) ∂volume =
              (∫ z in U', H z * dFi i z ∂volume) +
                ∫ z in U', Fcoord i z * dH i z ∂volume := by
          calc
            ∫ z in U', fderiv ℝ J z (pdir i) ∂volume =
                ∫ z in U', (H z * dFi i z + Fcoord i z * dH i z) ∂volume := by
              apply setIntegral_congr_ae hU'open.measurableSet
              filter_upwards [] with z hz
              exact hJderiv z hz
            _ = _ := integral_add (hterm1Rest i) (hterm2Rest i)
        rw [hsetEq] at hJzeroSet
        linarith
      have hsumTerm1Int : Integrable
          (fun z => ∑ i : Fin d, H z * dFi i z) (volume.restrict U') :=
        integrable_finsetSum Finset.univ (fun i _ => hterm1Rest i)
      have hsumTerm2Int : Integrable
          (fun z => ∑ i : Fin d, Fcoord i z * dH i z) (volume.restrict U') :=
        integrable_finsetSum Finset.univ (fun i _ => hterm2Rest i)
      have hdivIBP :
          ∫ z in U', divFlux z ∂volume =
            -(∫ z in U', ψ2 z * inner ℝ (Fδ z) (GKEK.gradP fδ z) ∂volume) -
              2 * (∫ z in U', ψ z * fδ z *
                inner ℝ (Fδ z) (GKEK.gradP ψ z) ∂volume) := by
        have hpoint1 (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
            divFlux z = ∑ i : Fin d, H z * dFi i z := by
          dsimp [divFlux, H]
          rw [hdivAsSum z hz]
          simp_rw [Finset.mul_sum]
        have hpoint2 (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
            (∑ i : Fin d, Fcoord i z * dH i z) =
              ψ2 z * inner ℝ (Fδ z) (GKEK.gradP fδ z) +
                2 * (ψ z * fδ z * inner ℝ (Fδ z) (GKEK.gradP ψ z)) := by
          calc
            (∑ i : Fin d, Fcoord i z * dH i z) =
                ∑ i : Fin d, Fδ z i *
                  (ψ2 z * GKEK.gradP fδ z i +
                    2 * ψ z * fδ z * GKEK.gradP ψ z i) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp only [Fcoord, hdHFormula i z hz]
            _ = ψ2 z * (∑ i : Fin d, Fδ z i * GKEK.gradP fδ z i) +
                2 * (ψ z * fδ z *
                  (∑ i : Fin d, Fδ z i * GKEK.gradP ψ z i)) := by
              calc
                _ = ∑ i : Fin d,
                      (ψ2 z * (Fδ z i * GKEK.gradP fδ z i) +
                        (2 * (ψ z * fδ z)) *
                          (Fδ z i * GKEK.gradP ψ z i)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
                _ = (∑ i : Fin d, ψ2 z *
                      (Fδ z i * GKEK.gradP fδ z i)) +
                    ∑ i : Fin d, (2 * (ψ z * fδ z)) *
                      (Fδ z i * GKEK.gradP ψ z i) := Finset.sum_add_distrib ..
                _ = ψ2 z * (∑ i : Fin d, Fδ z i * GKEK.gradP fδ z i) +
                    (2 * (ψ z * fδ z)) *
                      (∑ i : Fin d, Fδ z i * GKEK.gradP ψ z i) := by
                  rw [Finset.mul_sum, Finset.mul_sum]
                _ = _ := by ring
            _ = ψ2 z * inner ℝ (Fδ z) (GKEK.gradP fδ z) +
                2 * (ψ z * fδ z * inner ℝ (Fδ z) (GKEK.gradP ψ z)) := by
              have hsumF : (∑ i : Fin d, Fδ z i * GKEK.gradP fδ z i) =
                  ∑ i : Fin d, GKEK.gradP fδ z i * Fδ z i := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
              have hsumψ : (∑ i : Fin d, Fδ z i * GKEK.gradP ψ z i) =
                  ∑ i : Fin d, GKEK.gradP ψ z i * Fδ z i := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
              rw [PiLp.inner_apply, PiLp.inner_apply]
              simp only [RCLike.inner_apply, Real.ringHom_apply]
              rw [hsumF, hsumψ]
        have hsumEq :
            (∫ z in U', divFlux z ∂volume) =
              ∫ z in U', (∑ i : Fin d, H z * dFi i z) ∂volume := by
          apply setIntegral_congr_ae hU'open.measurableSet
          filter_upwards [] with z hz
          exact hpoint1 z hz
        have hsumIBP :
            ∫ z in U', (∑ i : Fin d, H z * dFi i z) ∂volume =
              -∫ z in U', (∑ i : Fin d, Fcoord i z * dH i z) ∂volume := by
          rw [integral_finsetSum Finset.univ (fun i _ => hterm1Rest i),
            integral_finsetSum Finset.univ (fun i _ => hterm2Rest i)]
          simp_rw [hIBPcoord]
          simp
        rw [hsumEq, hsumIBP]
        have hsumInner :
            ∫ z in U', (∑ i : Fin d, Fcoord i z * dH i z) ∂volume =
              ∫ z in U', (ψ2 z * inner ℝ (Fδ z) (GKEK.gradP fδ z) +
                2 * (ψ z * fδ z * inner ℝ (Fδ z) (GKEK.gradP ψ z))) ∂volume := by
          apply setIntegral_congr_ae hU'open.measurableSet
          filter_upwards [] with z hz
          exact hpoint2 z hz
        rw [hsumInner, integral_add]
        · simp only [integral_const_mul]
          ring
        · have hinnerFCont : ContinuousOn
              (fun z => inner ℝ (Fδ z) (GKEK.gradP fδ z)) U' := by
            exact (hFδsmooth.continuousOn.inner
              (eeTerminalGradPContinuousOn U' hU'open fδ hfδsmooth'))
          exact (eeTerminalIntegrableCompactSupport hKcompact hKU'
            (hψ2smooth.continuous.continuousOn.mul hinnerFCont)
            (by
              change tsupport (fun z => ψ2 z *
                inner ℝ (Fδ z) (GKEK.gradP fδ z)) ⊆ K
              exact (tsupport_mul_subset_left
                (f := ψ2)
                (g := fun z => inner ℝ (Fδ z) (GKEK.gradP fδ z))).trans
                  hψ2support)).mono_measure Measure.restrict_le_self
        · have hinnerψCont : ContinuousOn
              (fun z => inner ℝ (Fδ z) (GKEK.gradP ψ z)) U' := by
            exact (hFδsmooth.continuousOn.inner
              (eeTerminalGradPContinuousOn U' hU'open ψ
                (hψsmooth.contDiffOn.mono (subset_univ U'))))
          have hbase : Integrable (fun z => ψ z * fδ z *
              inner ℝ (Fδ z) (GKEK.gradP ψ z)) volume :=
            eeTerminalIntegrableCompactSupport hKcompact hKU'
              ((hψsmooth.continuous.continuousOn.mul hfδsmooth'.continuousOn).mul
                hinnerψCont)
              (by
                exact (tsupport_mul_subset_left
                  (f := fun z => ψ z * fδ z)
                  (g := fun z => inner ℝ (Fδ z) (GKEK.gradP ψ z))).trans
                    ((tsupport_mul_subset_left (f := ψ) (g := fδ)).trans
                      (by intro z hz; exact hz)))
          exact (hbase.const_mul 2).mono_measure Measure.restrict_le_self
      calc
        -(1 / 2 : ℝ) * (∫ z in U', fδ z ^ 2 *
            GKEK.kineticTransport (fun w => ψ w ^ 2) z ∂volume) =
            ∫ z in U', energyFlux z ∂volume := by
          simpa [energyCutoff, fδ2, ψ2, pow_two] using hEnergyBalance
        _ ≤ (∫ z in U', divFlux z ∂volume) +
            ∫ z in U', lowerFlux z ∂volume := hweightedLe
        _ = -(∫ z in U', ψ z ^ 2 * inner ℝ (Fδ z)
              (GKEK.gradP fδ z) ∂volume) -
              2 * (∫ z in U', ψ z * fδ z *
                inner ℝ (Fδ z) (GKEK.gradP ψ z) ∂volume) +
              ∫ z in U', ψ z ^ 2 * fδ z * Gδ z ∂volume := by
          rw [hdivIBP]

end GKEK.Internal.Regularity

end
