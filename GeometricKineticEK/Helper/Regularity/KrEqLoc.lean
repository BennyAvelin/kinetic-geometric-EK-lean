/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqDefect
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Cutoff localization of kinetic subsolutions -/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal Topology Laplacian

namespace GKEK.Internal.Regularity

private noncomputable def locRadialCutoff {d : ℕ} (a b : ℝ)
    (x : GKEK.Pos d) : ℝ :=
  Real.smoothTransition ((b - ‖x‖) / (b - a))

private theorem locSmoothTransitionDerivativeBound :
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

private theorem locSmoothTransitionLipschitz :
    ∃ M : ℝ, 0 < M ∧
      LipschitzWith (Real.toNNReal M) Real.smoothTransition := by
  obtain ⟨M, hM, hbound⟩ := locSmoothTransitionDerivativeBound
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

private theorem locRadialCutoffSmooth {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (locRadialCutoff (d := d) a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hev : locRadialCutoff (d := d) a b =ᶠ[𝓝 (0 : GKEK.Pos d)]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds 0 ha] with y hy
      rw [locRadialCutoff, Real.smoothTransition.one_of_one_le]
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

private theorem locRadialCutoffRange {d : ℕ} {a b : ℝ} (x : GKEK.Pos d) :
    0 ≤ locRadialCutoff (d := d) a b x ∧
      locRadialCutoff (d := d) a b x ≤ 1 := by
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem locRadialCutoffEqOne {d : ℕ} {a b : ℝ}
    (hab : a < b) {x : GKEK.Pos d} (hx : ‖x‖ ≤ a) :
    locRadialCutoff (d := d) a b x = 1 := by
  rw [locRadialCutoff, Real.smoothTransition.one_of_one_le]
  apply (one_le_div (sub_pos.mpr hab)).2
  linarith

private theorem locRadialCutoffZero {d : ℕ} {a b : ℝ}
    (hab : a < b) {x : GKEK.Pos d} (hx : b ≤ ‖x‖) :
    locRadialCutoff (d := d) a b x = 0 := by
  rw [locRadialCutoff, Real.smoothTransition.zero_of_nonpos]
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · exact le_of_lt (sub_pos.mpr hab)

private theorem locRadialCutoffLipschitz {d : ℕ} {a b M : ℝ}
    (hab : a < b) (hM : LipschitzWith (Real.toNNReal M) Real.smoothTransition) :
    LipschitzWith (Real.toNNReal M * Real.toNNReal (b - a)⁻¹)
      (locRadialCutoff (d := d) a b) := by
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

private theorem locGradientNormLeOfLipschitz {d : ℕ} {f : GKEK.Pos d → ℝ}
    {C : NNReal} (hL : LipschitzWith C f) (x : GKEK.Pos d) :
    ‖gradient f x‖ ≤ (C : ℝ) := by
  have hfd := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := x)
  have hnorm : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
    rw [← (InnerProductSpace.toDual ℝ (GKEK.Pos d)).norm_map]
    simp
  rw [hnorm]
  exact_mod_cast hfd

private noncomputable def locTimeCutoff (R r t : ℝ) : ℝ :=
  Real.smoothTransition
      ((t + (((r + R) / 2) ^ 2 + r ^ 2) / 2) /
        ((((r + R) / 2) ^ 2 - r ^ 2) / 2)) *
    (1 - Real.smoothTransition ((t - ((r + R) / 2) ^ 2) / ((r + R) / 2) ^ 2))

private noncomputable def locCutoffCandidate {d : ℕ} (R r : ℝ)
    (z : ℝ × GKEK.Phase d) : ℝ :=
  let s := (r + R) / 2
  locTimeCutoff R r z.1 *
    locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q *
    locRadialCutoff (d := d) r ((s + r) / 2) z.2.p

private theorem locTimeCutoffSmooth {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrr : r < R) : ContDiff ℝ ∞ (locTimeCutoff R r) := by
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

private theorem locTimeCutoffRange {R r t : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrr : r < R) : 0 ≤ locTimeCutoff R r t ∧ locTimeCutoff R r t ≤ 1 := by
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

private theorem locTimeCutoffEqOne {R r t : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrr : r < R) (ht₁ : -r ^ 2 ≤ t) (ht₂ : t ≤ 0) :
    locTimeCutoff R r t = 1 := by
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

private theorem locRadialCutoffHasCompactSupport {d : ℕ} {a b : ℝ}
    (hab : a < b) :
    HasCompactSupport (locRadialCutoff (d := d) a b) := by
  rw [hasCompactSupport_def]
  apply (isCompact_closedBall (0 : GKEK.Pos d) b).of_isClosed_subset
    (isClosed_tsupport _)
  change tsupport (locRadialCutoff (d := d) a b) ⊆ Metric.closedBall 0 b
  apply closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  change locRadialCutoff (d := d) a b x ≠ 0 at hx
  by_contra hnot
  have hnot' : ¬ ‖x‖ ≤ b := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
  have hz := locRadialCutoffZero hab (le_of_not_ge hnot')
  exact hx hz

private theorem locTimeCutoffHasCompactSupport {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    HasCompactSupport (locTimeCutoff R r) := by
  rw [hasCompactSupport_def]
  let s : ℝ := (r + R) / 2
  let a : ℝ := -(s ^ 2 + r ^ 2) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  let K : Set ℝ := Set.Icc a (2 * s ^ 2)
  have hKcompact : IsCompact K := isCompact_Icc
  apply hKcompact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal ?_ hKcompact.isClosed
  intro t ht
  change locTimeCutoff R r t ≠ 0 at ht
  change a ≤ t ∧ t ≤ 2 * s ^ 2
  constructor
  ·
    by_contra hnot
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
    dsimp [locTimeCutoff, s, a] at ht
    rw [hzero'] at ht
    norm_num at ht
  ·
    by_contra hnot
    have hge : 2 * s ^ 2 ≤ t := le_of_not_ge hnot
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    have harg : 1 ≤ (t - s ^ 2) / s ^ 2 := by
      rw [le_div_iff₀ hs2]
      nlinarith
    have hone := Real.smoothTransition.one_of_one_le harg
    dsimp [locTimeCutoff, s] at ht
    exact ht (by simp [s, hone])

private theorem locTimeCutoffSupportBounds {R r t : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrr : r < R) (ht : locTimeCutoff R r t ≠ 0) :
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
    dsimp [locTimeCutoff]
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
    dsimp [locTimeCutoff]
    rw [hone]
    ring

private theorem locRadialCutoffSupportBound {d : ℕ} {a b : ℝ}
    (hab : a < b) {x : GKEK.Pos d}
    (hx : locRadialCutoff (d := d) a b x ≠ 0) : ‖x‖ < b := by
  by_contra hnot
  exact hx (locRadialCutoffZero hab (le_of_not_gt hnot))

private def locCutoffBox {d : ℕ} (R r : ℝ) : Set (ℝ × GKEK.Phase d) :=
  let s := (r + R) / 2
  let a := -((s ^ 2 + r ^ 2) / 2)
  let bq := (s ^ 3 + r ^ 3) / 2
  let bp := (s + r) / 2
  {z | z.1 ∈ Set.Icc a (2 * s ^ 2) ∧
    z.2.q ∈ Metric.closedBall 0 bq ∧ z.2.p ∈ Metric.closedBall 0 bp}

private theorem locCutoffBoxIsCompact {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (_hrr : r < R) :
    IsCompact (locCutoffBox (d := d) R r) := by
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
  have hclosed : IsClosed (locCutoffBox (d := d) R r) := by
    change IsClosed {z : ℝ × GKEK.Phase d | z.1 ∈ Set.Icc a (2 * s ^ 2) ∧
      z.2.q ∈ Metric.closedBall 0 bq ∧ z.2.p ∈ Metric.closedBall 0 bp}
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((Metric.isClosed_closedBall.preimage hqcont).inter
        (Metric.isClosed_closedBall.preimage hpcont))
  have hbounded : Bornology.IsBounded (locCutoffBox (d := d) R r) := by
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

private theorem locCutoffCandidateSmooth {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    ContDiff ℝ ∞ (locCutoffCandidate (d := d) R r) := by
  let s : ℝ := (r + R) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : r < s := by dsimp [s]; linarith
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      locTimeCutoff R r z.1) :=
    (locTimeCutoffSmooth hR hr hrr).comp contDiff_fst
  have hqrad : ContDiff ℝ ∞
      (locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2)) :=
    locRadialCutoffSmooth (by positivity) (by
      have hc : r ^ 3 < s ^ 3 := by
        exact pow_lt_pow_left₀ hsr (by positivity) (by norm_num)
      linarith)
  have hprad : ContDiff ℝ ∞
      (locRadialCutoff (d := d) r ((s + r) / 2)) :=
    locRadialCutoffSmooth hr (by linarith)
  have hqproj : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff.comp contDiff_snd
  have hpproj : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff.comp contDiff_snd
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q) :=
    hqrad.comp hqproj
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      locRadialCutoff (d := d) r ((s + r) / 2) z.2.p) :=
    hprad.comp hpproj
  change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
    locTimeCutoff R r z.1 *
      locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q *
      locRadialCutoff (d := d) r ((s + r) / 2) z.2.p)
  exact htime.mul hq |>.mul hp

private theorem locCutoffCandidateRange {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) (z : ℝ × GKEK.Phase d) :
    0 ≤ locCutoffCandidate (d := d) R r z ∧
      locCutoffCandidate (d := d) R r z ≤ 1 := by
  let s : ℝ := (r + R) / 2
  have hT := locTimeCutoffRange (R := R) (r := r) (t := z.1) hR hr hrr
  have hQ := locRadialCutoffRange (a := r ^ 3) (b := (s ^ 3 + r ^ 3) / 2) z.2.q
  have hP := locRadialCutoffRange (a := r) (b := (s + r) / 2) z.2.p
  have hTQ : 0 ≤ locTimeCutoff R r z.1 *
      locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q :=
    mul_nonneg hT.1 hQ.1
  have hTQle : locTimeCutoff R r z.1 *
      locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q ≤ 1 := by
    calc
      _ ≤ 1 * locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q :=
        mul_le_mul_of_nonneg_right hT.2 hQ.1
      _ ≤ 1 := by simpa using hQ.2
  constructor
  · dsimp [locCutoffCandidate]
    exact mul_nonneg hTQ hP.1
  · dsimp [locCutoffCandidate]
    calc
      _ ≤ 1 * locRadialCutoff (d := d) r ((s + r) / 2) z.2.p :=
        mul_le_mul_of_nonneg_right hTQle hP.1
      _ ≤ 1 := by simpa using hP.2

private theorem locCutoffCandidateEqOne {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    {z : ℝ × GKEK.Phase d}
    (hz : z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)) :
    locCutoffCandidate (d := d) R r z = 1 := by
  let s : ℝ := (r + R) / 2
  have htime : -r ^ 2 < z.1 ∧ z.1 ≤ 0 := by
    exact ⟨by simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz.1,
      by simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz.2.1⟩
  have hq : ‖z.2.q‖ < r ^ 3 := by
    simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz.2.2.1
  have hp : ‖z.2.p‖ < r := by
    simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz.2.2.2
  have hT := locTimeCutoffEqOne hR hr hrr htime.1.le htime.2
  have hc : r ^ 3 < s ^ 3 := by
    exact pow_lt_pow_left₀ (by dsimp [s]; linarith) (by positivity) (by norm_num)
  have hQ := locRadialCutoffEqOne (a := r ^ 3)
    (by linarith : r ^ 3 < (s ^ 3 + r ^ 3) / 2) hq.le
  have hP := locRadialCutoffEqOne (a := r)
    (by linarith [show r < s by dsimp [s]; linarith] : r < (s + r) / 2) hp.le
  simp [locCutoffCandidate, s, hT, hQ, hP]

private theorem locCutoffCandidateSupportBox {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    tsupport (locCutoffCandidate (d := d) R r) ⊆ locCutoffBox R r := by
  apply closure_minimal ?_ (locCutoffBoxIsCompact hR hr hrr).isClosed
  intro z hz
  change locCutoffCandidate (d := d) R r z ≠ 0 at hz
  let s : ℝ := (r + R) / 2
  have hparts : locTimeCutoff R r z.1 ≠ 0 ∧
      locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q ≠ 0 ∧
      locRadialCutoff (d := d) r ((s + r) / 2) z.2.p ≠ 0 := by
    dsimp [locCutoffCandidate] at hz
    rcases mul_ne_zero_iff.mp hz with ⟨hTQ, hP⟩
    rcases mul_ne_zero_iff.mp hTQ with ⟨hT, hQ⟩
    exact ⟨hT, hQ, hP⟩
  have ht := locTimeCutoffSupportBounds hR hr hrr hparts.1
  have hq : ‖z.2.q‖ < (s ^ 3 + r ^ 3) / 2 :=
    locRadialCutoffSupportBound (by
      have hsr : r < s := by dsimp [s]; linarith
      have hc : r ^ 3 < s ^ 3 :=
        pow_lt_pow_left₀ hsr (by positivity) (by norm_num)
      linarith) hparts.2.1
  have hp : ‖z.2.p‖ < (s + r) / 2 :=
    locRadialCutoffSupportBound (by linarith [show r < s by dsimp [s]; linarith]) hparts.2.2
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

private theorem locCutoffCandidateHasCompactSupport {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    HasCompactSupport (locCutoffCandidate (d := d) R r) := by
  rw [hasCompactSupport_def]
  exact IsCompact.of_isClosed_subset (locCutoffBoxIsCompact hR hr hrr)
    (isClosed_tsupport _) (locCutoffCandidateSupportBox hR hr hrr)

private theorem locCutoffCandidateSupportInside {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    tsupport (locCutoffCandidate (d := d) R r) ⊆
      {z : ℝ × GKEK.Phase d | -((r + R) / 2) ^ 2 < z.1 ∧
        ‖z.2.q‖ < ((r + R) / 2) ^ 3 ∧ ‖z.2.p‖ < (r + R) / 2} := by
  have hs : r < (r + R) / 2 := by linarith
  have hbox := locCutoffCandidateSupportBox (d := d) hR hr hrr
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

private theorem locCutoffCandidateCore {d : ℕ} (R r : ℝ)
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R) :
    ∃ χ : ℝ × GKEK.Phase d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0), χ z = 1) ∧
      tsupport χ ⊆ {z : ℝ × GKEK.Phase d | -((r + R) / 2) ^ 2 < z.1 ∧
        ‖z.2.q‖ < ((r + R) / 2) ^ 3 ∧ ‖z.2.p‖ < (r + R) / 2} ∧
      χ = locCutoffCandidate R r := by
  refine ⟨locCutoffCandidate R r, locCutoffCandidateSmooth hR hr hrr,
    locCutoffCandidateHasCompactSupport hR hr hrr, ?_, ?_, ?_, rfl⟩
  · exact locCutoffCandidateRange hR hr hrr
  · intro z hz
    exact locCutoffCandidateEqOne hR hr hrr hz
  · exact locCutoffCandidateSupportInside hR hr hrr

private noncomputable def locCutoffSlope : ℝ :=
  Classical.choose locSmoothTransitionLipschitz

private theorem locCutoffSlopeSpec :
    0 < locCutoffSlope ∧
      LipschitzWith (Real.toNNReal locCutoffSlope) Real.smoothTransition :=
  Classical.choose_spec locSmoothTransitionLipschitz

private theorem locOneSubLipschitz {E : Type*} [PseudoMetricSpace E]
    {C : NNReal} {f : E → ℝ} (hf : LipschitzWith C f) :
    LipschitzWith C (fun x => 1 - f x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  calc
    |(1 - f x) - (1 - f y)| = |f y - f x| := by congr 1; ring
    _ = dist (f x) (f y) := by rw [Real.dist_eq, abs_sub_comm]
    _ ≤ C * dist x y := hf.dist_le_mul x y

private theorem locConstMulLipschitz {E : Type*} [PseudoMetricSpace E]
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

private theorem locProductLipschitzUnitInterval {E : Type*} [PseudoMetricSpace E]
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

private theorem locAffineTransitionLipschitz {a b : ℝ} (hb : 0 < b) :
    LipschitzWith
      (Real.toNNReal locCutoffSlope * Real.toNNReal b⁻¹)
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
  exact locCutoffSlopeSpec.2.comp harg

private theorem locTimeCutoffLipschitz {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrr : r < R) :
    LipschitzWith
      ((Real.toNNReal locCutoffSlope *
          Real.toNNReal ((((r + R) / 2) ^ 2 - r ^ 2) / 2)⁻¹) +
        (Real.toNNReal locCutoffSlope * Real.toNNReal (((r + R) / 2) ^ 2)⁻¹))
      (locTimeCutoff R r) := by
  let s : ℝ := (r + R) / 2
  let w : ℝ := (s ^ 2 - r ^ 2) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : r < s := by dsimp [s]; linarith
  have hw : 0 < w := by
    dsimp [w]
    nlinarith [mul_pos (sub_pos.mpr hsr) (show 0 < s + r by positivity)]
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hfirst : LipschitzWith (Real.toNNReal locCutoffSlope * Real.toNNReal w⁻¹)
      (fun t : ℝ => Real.smoothTransition ((t + (s ^ 2 + r ^ 2) / 2) / w)) := by
    simpa [sub_neg_eq_add] using
      (locAffineTransitionLipschitz (a := -((s ^ 2 + r ^ 2) / 2)) hw)
  have hsecond : LipschitzWith (Real.toNNReal locCutoffSlope * Real.toNNReal (s ^ 2)⁻¹)
      (fun t : ℝ => 1 - Real.smoothTransition ((t - s ^ 2) / s ^ 2)) := by
    simpa using locOneSubLipschitz
      (locAffineTransitionLipschitz (a := s ^ 2) hs2)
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
    ((Real.toNNReal locCutoffSlope * Real.toNNReal w⁻¹) +
      (Real.toNNReal locCutoffSlope * Real.toNNReal (s ^ 2)⁻¹))
    (fun t : ℝ => Real.smoothTransition ((t + (s ^ 2 + r ^ 2) / 2) / w) *
      (1 - Real.smoothTransition ((t - s ^ 2) / s ^ 2)))
  exact locProductLipschitzUnitInterval hfirst hsecond hfirstRange hsecondRange

private theorem locRadialCutoffGradientBound {d : ℕ} {a b : ℝ}
    (hab : a < b) (x : GKEK.Pos d) :
    ‖gradient (locRadialCutoff (d := d) a b) x‖ ≤
      locCutoffSlope / (b - a) := by
  have hLip := locRadialCutoffLipschitz (d := d) hab
    (M := locCutoffSlope) locCutoffSlopeSpec.2
  have hgrad := locGradientNormLeOfLipschitz hLip x
  have hMcoe : (Real.toNNReal locCutoffSlope : ℝ) = locCutoffSlope :=
    Real.coe_toNNReal _ locCutoffSlopeSpec.1.le
  have hinv : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hab).le
  have hInvcoe : (Real.toNNReal (b - a)⁻¹ : ℝ) = (b - a)⁻¹ :=
    Real.coe_toNNReal _ hinv
  have hcoe : ((Real.toNNReal locCutoffSlope * Real.toNNReal (b - a)⁻¹ : NNReal) : ℝ) =
      locCutoffSlope / (b - a) := by
    rw [NNReal.coe_mul, hMcoe, hInvcoe]
    ring
  simpa [hcoe] using hgrad

private theorem locDerivAbsLeOfLipschitz {f : ℝ → ℝ} {C : NNReal}
    (hLip : LipschitzWith C f) (x : ℝ) :
    |deriv f x| ≤ (C : ℝ) := by
  have hfd := norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := x)
  calc
    |deriv f x| = ‖deriv f x‖ := (Real.norm_eq_abs _).symm
    _ = ‖fderiv ℝ f x‖ := norm_deriv_eq_norm_fderiv
    _ ≤ C := hfd

private theorem locCutoffCandidateTimeDerivativeBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    |GKEK.dT (locCutoffCandidate R r) z| ≤
      (Real.toNNReal locCutoffSlope *
          Real.toNNReal ((((r + R) / 2) ^ 2 - r ^ 2) / 2)⁻¹ : NNReal) +
        (Real.toNNReal locCutoffSlope *
          Real.toNNReal (((r + R) / 2) ^ 2)⁻¹ : NNReal) := by
  let c := locRadialCutoff (d := d) (r ^ 3)
      ((((r + R) / 2) ^ 3 + r ^ 3) / 2) z.2.q *
    locRadialCutoff (d := d) r ((((r + R) / 2) + r) / 2) z.2.p
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (locRadialCutoffRange _).1 (locRadialCutoffRange _).1
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have hq := (locRadialCutoffRange
      (d := d) (a := r ^ 3) (b := (((r + R) / 2) ^ 3 + r ^ 3) / 2) z.2.q)
    have hp := (locRadialCutoffRange
      (d := d) (a := r) (b := (((r + R) / 2) + r) / 2) z.2.p)
    nlinarith [mul_le_mul_of_nonneg_right hq.2 hp.1]
  have hLip0 := locTimeCutoffLipschitz hR hr hrr
  have hLip := locConstMulLipschitz hLip0 (by rw [abs_of_nonneg hc0]; exact hc1)
  have hslice : (fun t : ℝ => locCutoffCandidate R r (t, z.2)) =
      fun t => c * locTimeCutoff R r t := by
    funext t
    simp [locCutoffCandidate, c, mul_assoc, mul_comm]
  change |deriv (fun t : ℝ => locCutoffCandidate R r (t, z.2)) z.1| ≤ _
  rw [hslice]
  exact locDerivAbsLeOfLipschitz hLip z.1

private theorem locCutoffCandidatePGradientBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    ‖GKEK.gradP (locCutoffCandidate R r) z‖ ≤
      4 * locCutoffSlope / (R - r) := by
  let s : ℝ := (r + R) / 2
  let b : ℝ := (s + r) / 2
  let c := locTimeCutoff R r z.1 *
    locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) z.2.q
  have hs : r < s := by dsimp [s]; linarith
  have hb : r < b := by dsimp [b]; linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (locTimeCutoffRange hR hr hrr).1
      (locRadialCutoffRange _).1
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have ht := locTimeCutoffRange (R := R) (r := r) (t := z.1) hR hr hrr
    have hq := locRadialCutoffRange
      (d := d) (a := r ^ 3) (b := (s ^ 3 + r ^ 3) / 2) z.2.q
    nlinarith [mul_le_mul_of_nonneg_right ht.2 hq.1]
  have hradLip := locRadialCutoffLipschitz (d := d) (a := r) (b := b) hb
    (M := locCutoffSlope) locCutoffSlopeSpec.2
  have hLip := locConstMulLipschitz hradLip (by rw [abs_of_nonneg hc0]; exact hc1)
  have hslice : (fun p : GKEK.Pos d =>
      locCutoffCandidate R r (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => c * locRadialCutoff (d := d) r b p := by
    funext p
    simp [locCutoffCandidate, c, s, b, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      mul_comm]
  have hgrad := locGradientNormLeOfLipschitz hLip z.2.p
  have hMcoe : (Real.toNNReal locCutoffSlope : ℝ) = locCutoffSlope :=
    Real.coe_toNNReal _ locCutoffSlopeSpec.1.le
  have hgap : b - r = (R - r) / 4 := by dsimp [b, s]; ring
  have hgapPos : 0 < b - r := sub_pos.mpr hb
  have hinv : 0 ≤ (b - r)⁻¹ := inv_nonneg.mpr hgapPos.le
  have hInvcoe : (Real.toNNReal (b - r)⁻¹ : ℝ) = (b - r)⁻¹ :=
    Real.coe_toNNReal _ hinv
  have hcoe : ((Real.toNNReal locCutoffSlope * Real.toNNReal (b - r)⁻¹ : NNReal) : ℝ) =
      locCutoffSlope / (b - r) := by
    rw [NNReal.coe_mul, hMcoe, hInvcoe]
    ring
  have hgrad' : ‖GKEK.gradP (locCutoffCandidate R r) z‖ ≤ locCutoffSlope / (b - r) := by
    have hgradEq : GKEK.gradP (locCutoffCandidate R r) z =
        gradient (fun p => locCutoffCandidate R r (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := rfl
    rw [hgradEq, hslice]
    simpa [hcoe] using hgrad
  have hden : 0 < R - r := sub_pos.mpr hrr
  have hfinal : locCutoffSlope / (b - r) = 4 * locCutoffSlope / (R - r) := by
    rw [hgap]
    field_simp
  rw [← hfinal]
  exact hgrad'

private theorem locCutoffCandidateQGradientBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    ‖GKEK.gradQ (locCutoffCandidate R r) z‖ ≤
      4 * locCutoffSlope / (3 * r ^ 2 * (R - r)) := by
  let s : ℝ := (r + R) / 2
  let a : ℝ := r ^ 3
  let b : ℝ := (s ^ 3 + r ^ 3) / 2
  let c := locTimeCutoff R r z.1 *
    locRadialCutoff (d := d) r ((s + r) / 2) z.2.p
  have hs : r < s := by dsimp [s]; linarith
  have hsb : 0 < s := by dsimp [s]; positivity
  have hab : a < b := by
    dsimp [a, b]
    have : 0 < s ^ 3 - r ^ 3 := by nlinarith [mul_pos (sub_pos.mpr hs) (by positivity : 0 < s ^ 2 + s * r + r ^ 2)]
    linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (locTimeCutoffRange hR hr hrr).1
      (locRadialCutoffRange _).1
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have ht := locTimeCutoffRange (R := R) (r := r) (t := z.1) hR hr hrr
    have hp := locRadialCutoffRange
      (d := d) (a := r) (b := (s + r) / 2) z.2.p
    nlinarith [mul_le_mul_of_nonneg_right ht.2 hp.1]
  have hradLip := locRadialCutoffLipschitz (d := d) (a := a) (b := b) hab
    (M := locCutoffSlope) locCutoffSlopeSpec.2
  have hLip := locConstMulLipschitz hradLip (by rw [abs_of_nonneg hc0]; exact hc1)
  have hslice : (fun q : GKEK.Pos d =>
      locCutoffCandidate R r (z.1, GKEK.Phase.mk q z.2.p)) =
      fun q => c * locRadialCutoff (d := d) a b q := by
    funext q
    simp [locCutoffCandidate, c, s, a, b, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, mul_comm]
    ring
  have hgrad := locGradientNormLeOfLipschitz hLip z.2.q
  have hMcoe : (Real.toNNReal locCutoffSlope : ℝ) = locCutoffSlope :=
    Real.coe_toNNReal _ locCutoffSlopeSpec.1.le
  have hgapPos : 0 < b - a := sub_pos.mpr hab
  have hinv : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr hgapPos.le
  have hInvcoe : (Real.toNNReal (b - a)⁻¹ : ℝ) = (b - a)⁻¹ :=
    Real.coe_toNNReal _ hinv
  have hcoe : ((Real.toNNReal locCutoffSlope * Real.toNNReal (b - a)⁻¹ : NNReal) : ℝ) =
      locCutoffSlope / (b - a) := by
    rw [NNReal.coe_mul, hMcoe, hInvcoe]
    ring
  have hgrad' : ‖GKEK.gradQ (locCutoffCandidate R r) z‖ ≤ locCutoffSlope / (b - a) := by
    have hgradEq : GKEK.gradQ (locCutoffCandidate R r) z =
        gradient (fun q => locCutoffCandidate R r (z.1, GKEK.Phase.mk q z.2.p)) z.2.q := rfl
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
  have hscaled : locCutoffSlope / (b - a) ≤
      4 * locCutoffSlope / (3 * r ^ 2 * (R - r)) := by
    rw [div_le_div_iff₀ hgapPos hden]
    have hfactor : 0 ≤ 4 * locCutoffSlope :=
      mul_nonneg (by norm_num) locCutoffSlopeSpec.1.le
    have hmul := mul_le_mul_of_nonneg_left hgapLower hfactor
    nlinarith [hmul]
  exact hgrad'.trans hscaled

private theorem locCutoffCandidateTimeDerivativeRealBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    |GKEK.dT (locCutoffCandidate R r) z| ≤
      2 * locCutoffSlope / ((R - r) * r) +
        locCutoffSlope * R / ((R - r) * r ^ 2) := by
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
  have hMcoe : (Real.toNNReal locCutoffSlope : ℝ) = locCutoffSlope :=
    Real.coe_toNNReal _ locCutoffSlopeSpec.1.le
  have hcoeff :
      ((Real.toNNReal locCutoffSlope * Real.toNNReal w⁻¹) +
          (Real.toNNReal locCutoffSlope * Real.toNNReal (s ^ 2)⁻¹) : NNReal) =
        (locCutoffSlope / w + locCutoffSlope / s ^ 2 : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hMcoe, hWcoe, hScoe]
    ring
  have htime := locCutoffCandidateTimeDerivativeBound hR hr hrr z
  have htimeReal : |GKEK.dT (locCutoffCandidate R r) z| ≤
      locCutoffSlope / w + locCutoffSlope / s ^ 2 := by
    calc
      |GKEK.dT (locCutoffCandidate R r) z| ≤
          ((Real.toNNReal locCutoffSlope * Real.toNNReal w⁻¹) +
            (Real.toNNReal locCutoffSlope * Real.toNNReal (s ^ 2)⁻¹) : NNReal) := htime
      _ = locCutoffSlope / w + locCutoffSlope / s ^ 2 := hcoeff
  have hδr : 0 < (R - r) * r := mul_pos hdelta hr
  have hfirst : locCutoffSlope / w ≤ 2 * locCutoffSlope / ((R - r) * r) := by
    rw [div_le_div_iff₀ hw hδr]
    have hfactor : 0 ≤ 2 * locCutoffSlope :=
      mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) locCutoffSlopeSpec.1.le
    have hmul := mul_le_mul_of_nonneg_left hdeltaR hfactor
    nlinarith [hmul]
  have hr2s2 : r ^ 2 ≤ s ^ 2 := by nlinarith [hsr, hr]
  have hsecond₁ : locCutoffSlope / s ^ 2 ≤ locCutoffSlope / r ^ 2 := by
    rw [div_le_div_iff₀ hs2 (sq_pos_of_pos hr)]
    exact mul_le_mul_of_nonneg_left hr2s2 locCutoffSlopeSpec.1.le
  have hratio : 1 ≤ R / (R - r) := by
    rw [le_div_iff₀ hdelta]
    nlinarith [hr]
  have hsecond₂ : locCutoffSlope / r ^ 2 ≤
      locCutoffSlope * R / ((R - r) * r ^ 2) := by
    have hbase : locCutoffSlope / r ^ 2 ≤
        (locCutoffSlope / r ^ 2) * (R / (R - r)) := by
      simpa using mul_le_mul_of_nonneg_left hratio
        (div_nonneg locCutoffSlopeSpec.1.le (sq_nonneg r))
    have heq : (locCutoffSlope / r ^ 2) * (R / (R - r)) =
        locCutoffSlope * R / ((R - r) * r ^ 2) := by
      field_simp
    rw [← heq]
    exact hbase
  calc
    |GKEK.dT (locCutoffCandidate R r) z| ≤
        locCutoffSlope / w + locCutoffSlope / s ^ 2 := htimeReal
    _ ≤ 2 * locCutoffSlope / ((R - r) * r) +
          locCutoffSlope * R / ((R - r) * r ^ 2) :=
      add_le_add hfirst (hsecond₁.trans hsecond₂)

private theorem locCutoffCandidateQTransportBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    |inner ℝ z.2.p (GKEK.gradQ (locCutoffCandidate R r) z)| ≤
      4 * locCutoffSlope * R / (3 * r ^ 2 * (R - r)) := by
  let s : ℝ := (r + R) / 2
  let b : ℝ := (s + r) / 2
  let c := locTimeCutoff R r z.1 *
    locRadialCutoff (d := d) r b z.2.p
  have hs : r < s := by dsimp [s]; linarith
  have hb : r < b := by dsimp [b]; linarith
  have hslice : (fun q : GKEK.Pos d =>
      locCutoffCandidate R r (z.1, GKEK.Phase.mk q z.2.p)) =
      fun q => c * locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) q := by
    funext q
    simp [locCutoffCandidate, c, s, b, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, mul_comm]
    ring
  have hgradEq : GKEK.gradQ (locCutoffCandidate R r) z =
      gradient (fun q => locCutoffCandidate R r (z.1, GKEK.Phase.mk q z.2.p)) z.2.q := rfl
  have hgradBound := locCutoffCandidateQGradientBound hR hr hrr z
  by_cases hc : c = 0
  · have hconst : (fun q : GKEK.Pos d =>
        c * locRadialCutoff (d := d) (r ^ 3) ((s ^ 3 + r ^ 3) / 2) q) =
        fun _ => (0 : ℝ) := by
      funext q
      simp [hc]
    have hzero : GKEK.gradQ (locCutoffCandidate R r) z = 0 := by
      rw [hgradEq, hslice, hconst]
      simp
    have hden : 0 < 3 * r ^ 2 * (R - r) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr)) (sub_pos.mpr hrr)
    have hn : 0 ≤ 4 * locCutoffSlope * R :=
      mul_nonneg (mul_nonneg (by norm_num) locCutoffSlopeSpec.1.le) hR.le
    have hnonneg : 0 ≤ 4 * locCutoffSlope * R / (3 * r ^ 2 * (R - r)) :=
      div_nonneg hn hden.le
    simpa [hzero] using hnonneg
  · have hpRadial : locRadialCutoff (d := d) r b z.2.p ≠ 0 := by
      intro hzero
      apply hc
      simp [c, hzero]
    have hpOut : ‖z.2.p‖ < b := by
      by_contra hnot
      have hz := locRadialCutoffZero (d := d) (a := r) (b := b) hb
        (le_of_not_gt hnot)
      exact hpRadial hz
    have hsR : s ≤ R := by dsimp [s]; linarith
    have hpR : ‖z.2.p‖ ≤ R := by dsimp [b] at hpOut; nlinarith
    have hgradNonneg : 0 ≤ ‖GKEK.gradQ (locCutoffCandidate R r) z‖ := norm_nonneg _
    have hinner := abs_real_inner_le_norm z.2.p (GKEK.gradQ (locCutoffCandidate R r) z)
    have hqbound : 0 ≤ 4 * locCutoffSlope / (3 * r ^ 2 * (R - r)) := by
      apply div_nonneg
      · exact mul_nonneg (by norm_num) locCutoffSlopeSpec.1.le
      · exact le_of_lt (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr))
          (sub_pos.mpr hrr))
    have hprod : ‖z.2.p‖ * ‖GKEK.gradQ (locCutoffCandidate R r) z‖ ≤
        R * (4 * locCutoffSlope / (3 * r ^ 2 * (R - r))) :=
      mul_le_mul hpR hgradBound hgradNonneg (by positivity)
    calc
      |inner ℝ z.2.p (GKEK.gradQ (locCutoffCandidate R r) z)| ≤
          ‖z.2.p‖ * ‖GKEK.gradQ (locCutoffCandidate R r) z‖ := hinner
      _ ≤ R * (4 * locCutoffSlope / (3 * r ^ 2 * (R - r))) := hprod
      _ = 4 * locCutoffSlope * R / (3 * r ^ 2 * (R - r)) := by ring

private theorem locCutoffCandidateTransportBound {d : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr : r < R)
    (z : ℝ × GKEK.Phase d) :
    |GKEK.kineticTransport (locCutoffCandidate R r) z| ≤
      10 * locCutoffSlope *
        ((R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * (r ^ 2)⁻¹) := by
  let δ : ℝ := R - r
  have hδ : 0 < δ := by dsimp [δ]; exact sub_pos.mpr hrr
  have htime := locCutoffCandidateTimeDerivativeRealBound hR hr hrr z
  have hq := locCutoffCandidateQTransportBound hR hr hrr z
  have htimeEq :
      2 * locCutoffSlope / (δ * r) +
          locCutoffSlope * R / (δ * r ^ 2) =
        2 * locCutoffSlope * (δ⁻¹ * r⁻¹) +
          locCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) := by
    field_simp
  have hqTarget :
      4 * locCutoffSlope * R / (3 * r ^ 2 * δ) ≤
        2 * locCutoffSlope * R / (δ * r ^ 2) := by
    have hden₁ : 0 < 3 * r ^ 2 * δ :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr)) hδ
    have hden₂ : 0 < δ * r ^ 2 := mul_pos hδ (sq_pos_of_pos hr)
    rw [div_le_div_iff₀ hden₁ hden₂]
    ring_nf
    have hfactor : 0 < locCutoffSlope * R * δ * r ^ 2 :=
      mul_pos (mul_pos (mul_pos locCutoffSlopeSpec.1 hR) hδ) (sq_pos_of_pos hr)
    nlinarith [hfactor]
  have hqEq : 2 * locCutoffSlope * R / (δ * r ^ 2) =
      2 * locCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) := by
    field_simp
  have htime' : |GKEK.dT (locCutoffCandidate R r) z| ≤
      2 * locCutoffSlope * (δ⁻¹ * r⁻¹) +
        locCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) := by
    rw [← htimeEq]
    exact htime
  have hq' : |inner ℝ z.2.p (GKEK.gradQ (locCutoffCandidate R r) z)| ≤
      2 * locCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) := by
    rw [← hqEq]
    exact hq.trans hqTarget
  have hA : 0 ≤ δ⁻¹ * r⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hδ.le) (inv_nonneg.mpr hr.le)
  have hB : 0 ≤ R * δ⁻¹ * (r ^ 2)⁻¹ := by
    exact mul_nonneg (mul_nonneg hR.le (inv_nonneg.mpr hδ.le))
      (inv_nonneg.mpr (sq_nonneg r))
  have hsum : |GKEK.dT (locCutoffCandidate R r) z| +
      |inner ℝ z.2.p (GKEK.gradQ (locCutoffCandidate R r) z)| ≤
      10 * locCutoffSlope * (δ⁻¹ * r⁻¹ + R * δ⁻¹ * (r ^ 2)⁻¹) := by
    calc
      _ ≤ 2 * locCutoffSlope * (δ⁻¹ * r⁻¹) +
            locCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) +
            2 * locCutoffSlope * (R * δ⁻¹ * (r ^ 2)⁻¹) :=
        add_le_add htime' hq'
      _ ≤ 10 * locCutoffSlope * (δ⁻¹ * r⁻¹ + R * δ⁻¹ * (r ^ 2)⁻¹) := by
        nlinarith [locCutoffSlopeSpec.1]
  unfold GKEK.kineticTransport
  calc
    |GKEK.dT (locCutoffCandidate R r) z +
        inner ℝ z.2.p (GKEK.gradQ (locCutoffCandidate R r) z)| ≤
        |GKEK.dT (locCutoffCandidate R r) z| +
          |inner ℝ z.2.p (GKEK.gradQ (locCutoffCandidate R r) z)| := abs_add_le _ _
    _ ≤ 10 * locCutoffSlope * (δ⁻¹ * r⁻¹ + R * δ⁻¹ * (r ^ 2)⁻¹) := hsum

set_option linter.style.haveILetI false in
private theorem locWithDensityRegular {α : Type*} [TopologicalSpace α]
    [PseudoMetrizableSpace α] [SigmaCompactSpace α] [MeasurableSpace α] [BorelSpace α]
    {m : Measure α} [IsLocallyFiniteMeasure m] {ρ : α → ℝ≥0∞}
    (hρ : ρ ≤ᵐ[m] (fun _ => 1)) : Measure.Regular (m.withDensity ρ) := by
  have hle : m.withDensity ρ ≤ m := by
    calc
      m.withDensity ρ ≤ m.withDensity 1 := withDensity_mono hρ
      _ = m := withDensity_one
  letI localizationWeightedMeasureLocallyFinite :
      IsLocallyFiniteMeasure (m.withDensity ρ) :=
    Measure.isLocallyFiniteMeasure_of_le hle
  infer_instance

set_option linter.style.haveILetI false in
private theorem locLocallyMemLpToIntegrableOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (f : ℝ × GKEK.Phase d → F)
    (hf : GKEK.LocallyMemLpOn volume U f) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hmem := hf K hK hKU
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI localizationCompactSetFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem locIntegrableMulCompact {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    (f ψ : ℝ × GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume U f)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) : IntegrableOn (fun z => f z * ψ z) U volume := by
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  have hK : IsCompact K := by
    rw [hasCompactSupport_def] at hψc
    change IsCompact (tsupport ψ)
    exact hψc
  have hfK : MemLp f (2 : ℝ≥0∞) (volume.restrict K) := hf K hK hψU
  have hψLp : MemLp ψ (2 : ℝ≥0∞) volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hψK : MemLp ψ (2 : ℝ≥0∞) (volume.restrict K) :=
    hψLp.mono_measure Measure.restrict_le_self
  have hprod : MemLp (fun z => f z * ψ z) 1 (volume.restrict K) :=
    MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hfK hψK
  have hprodK : Integrable (fun z => f z * ψ z) (volume.restrict K) :=
    memLp_one_iff_integrable.mp hprod
  have hsupp : Function.support (fun z => f z * ψ z) ⊆ K := by
    intro z hz
    apply subset_tsupport ψ
    apply Function.mem_support.mpr
    intro hψz
    apply hz
    simp [hψz]
  have hprodAll : Integrable (fun z => f z * ψ z) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
  exact hprodAll.integrableOn

set_option linter.style.haveILetI false in
private theorem locWeakGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₁)
    (h₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  have hcomponent (i : Fin d) :
      ∀ᵐ z ∂volume, z ∈ U → g₁ z i = g₂ z i := by
    have hlocCoord (g : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hg : GKEK.HasWeakMomentumGradientSpacetimeOn U f g) :
        LocallyIntegrableOn (fun z => g z i) U volume := by
      rw [locallyIntegrableOn_iff hU.isLocallyClosed]
      intro K hKU hK
      have hKmem := hg.2.2.2.1 K hK hKU
      have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
      letI localizationCoordinateFinite : IsFiniteMeasure (volume.restrict K) :=
        ⟨by simpa using hKfinite⟩
      have hKcoord : MemLp (fun z => g z i) 2 (volume.restrict K) := by
        change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (g z))
          2 (volume.restrict K)
        exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
      exact hKcoord.integrable (by norm_num)
    have hloc : LocallyIntegrableOn (fun z => g₁ z i - g₂ z i) U volume :=
      (hlocCoord g₁ h₁).sub (hlocCoord g₂ h₂)
    have hdiff : ∀ᵐ z ∂volume, z ∈ U → g₁ z i - g₂ z i = 0 :=
      hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
        intro ψ hψsmooth hψcompact hψsupport
        have hprod (g : ℝ × GKEK.Phase d → GKEK.Pos d)
            (hg : LocallyIntegrableOn (fun z => g z i) U volume) :
            Integrable (fun z => g z i * ψ z) volume := by
          have hlocprod : LocallyIntegrableOn (fun z => g z i * ψ z) U volume :=
            hg.mul_continuousOn hψsmooth.continuous.continuousOn hU.isLocallyClosed
          have hprodK : IntegrableOn (fun z => g z i * ψ z) (tsupport ψ) volume :=
            hlocprod.integrableOn_compact_subset hψsupport hψcompact
          have hsupp : Function.support (fun z => g z i * ψ z) ⊆ tsupport ψ := by
            intro z hz
            apply subset_tsupport ψ
            apply Function.mem_support.mpr
            intro hψz
            apply hz
            simp [hψz]
          exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
        have hg₁i : LocallyIntegrableOn (fun z => g₁ z i) U volume := hlocCoord g₁ h₁
        have hg₂i : LocallyIntegrableOn (fun z => g₂ z i) U volume := hlocCoord g₂ h₂
        have hprod₁ := hprod g₁ hg₁i
        have hprod₂ := hprod g₂ hg₂i
        have hEq₁ := h₁.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
        have hEq₂ := h₂.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
        have hzero : ∫ z, ψ z • (g₁ z i - g₂ z i) ∂volume = 0 := by
          have hset : ∫ z in U, (g₁ z i - g₂ z i) * ψ z ∂volume = 0 := by
            rw [show (fun z => (g₁ z i - g₂ z i) * ψ z) =
              (fun z => g₁ z i * ψ z - g₂ z i * ψ z) by funext z; ring]
            rw [integral_sub hprod₁.integrableOn hprod₂.integrableOn]
            have hEq₁' : (∫ z in U, g₁ z i * ψ z ∂volume) =
                -(∫ z in U, f z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
              linarith [hEq₁]
            have hEq₂' : (∫ z in U, g₂ z i * ψ z ∂volume) =
                -(∫ z in U, f z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
              linarith [hEq₂]
            rw [hEq₁', hEq₂']
            ring
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
          · simpa [smul_eq_mul, mul_comm] using hset
          · intro z hz
            have hψz : ψ z = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hs => hz (hψsupport hs))
            simp [hψz]
        exact hzero)
    filter_upwards [hdiff] with z hz
    intro hzU
    exact sub_eq_zero.mp (hz hzU)
  have hAll : ∀ᵐ z ∂volume, ∀ i, z ∈ U → g₁ z i = g₂ z i :=
    ae_all_iff.2 hcomponent
  apply (ae_restrict_iff' hU.measurableSet).2
  filter_upwards [hAll] with z hz
  intro hzU
  ext i
  exact hz i hzU

private theorem locDefectWitness {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hfH : f ∈ GKEK.HSpace U) (hf : GKEK.IsWeakSubsolution U A B S f) :
    ∃ g : ℝ × GKEK.Phase d → GKEK.Pos d,
    ∃ m : Measure {z : ℝ × GKEK.Phase d // z ∈ U},
      GKEK.WeakSubsolutionWithGradient U A B S f g ∧
      Measure.Regular m ∧ IsFiniteMeasureOnCompacts m ∧
      (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (g z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (g z) + S z) * φ z) U volume ∧
        Integrable (fun z : {z : ℝ × GKEK.Phase d // z ∈ U} => φ z.1) m ∧
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume +
            ∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume -
              ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m) := by
  obtain ⟨g₀, hweak₀⟩ := hf
  obtain ⟨g, m, hgrad, hmregular, hmfinite, hequation⟩ :=
    weakSubsolutionDefectMeasure U hU lam Λ A B S f hcoef hfH ⟨g₀, hweak₀⟩
  have hgradAE := locWeakGradientUnique hU hgrad hweak₀.1
  have hweak : GKEK.WeakSubsolutionWithGradient U A B S f g := by
    refine ⟨hgrad, ?_⟩
    intro φ hφ hφsupport hφnonneg
    have hineq := hweak₀.2 φ hφ hφsupport hφnonneg
    have hflux :
        ∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume =
          ∫ z in U, inner ℝ (A z (g₀ z)) (GKEK.gradP φ z) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hgradAE] with z hz
      simp [hz]
    have hsource :
        ∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume =
          ∫ z in U, (inner ℝ (B z) (g₀ z) + S z) * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hgradAE] with z hz
      simp [hz]
    rw [← hflux, ← hsource] at hineq
    exact hineq
  refine ⟨g, m, hweak, hmregular, hmfinite, ?_⟩
  intro φ hφ hφU
  exact hequation φ hφ hφU

private def locPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem locPhasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    locPhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private theorem locPhaseMkAdd {d : ℕ} (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem locPhaseMkZero {d : ℕ} :
    (GKEK.Phase.mk (0 : GKEK.Pos d) 0 : GKEK.Phase d) = 0 := by
  apply WithLp.ofLp_injective
  rfl

private theorem locPhaseMkQP {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private def locPhaseIntoSpaceTime {d : ℕ}
    (A : GKEK.Pos d →L[ℝ] GKEK.Phase d) :
    GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod A

private theorem locFDerivAffineCompApply {E F : Type*}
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

private theorem locPSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) p e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    locPhasePairLinear 0 (ContinuousLinearMap.id ℝ (GKEK.Pos d))
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := locPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk q 0)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk q x) := by
    apply Prod.ext
    · simp [L, locPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk q 0 = GKEK.Phase.mk q x
      rw [locPhasePairLinear_apply, ← locPhaseMkAdd]
      simp
  have hpoint : L p + a = (t, GKEK.Phase.mk q p) := hmap p
  have hcomp := locFDerivAffineCompApply g L a p e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := by rfl
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
      congr 2

private theorem locQSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) q e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    locPhasePairLinear (ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := locPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk x p) := by
    apply Prod.ext
    · simp [L, locPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p
      rw [locPhasePairLinear_apply, ← locPhaseMkAdd]
      simp
  have hpoint : L q + a = (t, GKEK.Phase.mk q p) := hmap q
  have hcomp := locFDerivAffineCompApply g L a q e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := by rfl
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
      congr 2

private theorem locTimeFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hcomp := locFDerivAffineCompApply φ L a z.1 1
    (by simpa [hpoint] using hφ.contDiffAt.differentiableAt (by norm_num))
  have hline : (fun t : ℝ => φ (t, z.2)) = fun t => φ (L t + a) := by
    funext t
    simp [L, a]
  have hlineSmooth : ContDiff ℝ ∞ (fun t : ℝ => φ (t, z.2)) := by
    apply hφ.comp
    fun_prop
  rw [GKEK.dT, hline]
  change deriv (fun t : ℝ => φ (L t + a)) z.1 = _
  calc
    deriv (fun t : ℝ => φ (L t + a)) z.1 =
        fderiv ℝ (fun t : ℝ => φ (L t + a)) z.1 1 :=
      (fderiv_apply_one_eq_deriv
        (f := fun t : ℝ => φ (L t + a)) (x := z.1)).symm
    _ = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
      simpa [L, a, locPhaseMkZero] using hcomp

private theorem locGradientCoordinate {d : ℕ} (g : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  calc
    gradient g x i = inner ℝ (gradient g x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ g x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem locDerivativesZeroOutsideSupport {d : ℕ}
    (χ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport χ) :
    GKEK.gradP χ z = 0 ∧ GKEK.gradQ χ z = 0 ∧ GKEK.dT χ z = 0 := by
  have hfd : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have hdiff : DifferentiableAt ℝ χ z := hχ.differentiable (by norm_num) z
  have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := by
    exact Prod.ext rfl (locPhaseMkQP z.2)
  have hp : GKEK.gradP χ z = 0 := by
    ext i
    change gradient (fun p : GKEK.Pos d => χ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = 0
    rw [locGradientCoordinate, locPSliceFDeriv χ z.1 z.2.q z.2.p
      (EuclideanSpace.single i 1) hdiff, hpoint, hfd]
    simp
  have hq : GKEK.gradQ χ z = 0 := by
    ext i
    change gradient (fun q : GKEK.Pos d => χ (z.1, GKEK.Phase.mk q z.2.p))
      z.2.q i = 0
    rw [locGradientCoordinate, locQSliceFDeriv χ z.1 z.2.q z.2.p
      (EuclideanSpace.single i 1) hdiff, hpoint, hfd]
    simp
  have ht : GKEK.dT χ z = 0 := by
    rw [locTimeFDeriv χ hχ z, hfd]
    simp
  exact ⟨hp, hq, ht⟩

private theorem locGradPSupportSubset {d : ℕ}
    (χ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    tsupport (GKEK.gradP χ) ⊆ tsupport χ := by
  change closure (Function.support (GKEK.gradP χ)) ⊆ tsupport χ
  apply closure_minimal ?_ (isClosed_tsupport χ)
  intro z hz
  by_contra hnot
  exact hz (locDerivativesZeroOutsideSupport χ hχ z hnot).1

private theorem locGradQSupportSubset {d : ℕ}
    (χ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    tsupport (GKEK.gradQ χ) ⊆ tsupport χ := by
  change closure (Function.support (GKEK.gradQ χ)) ⊆ tsupport χ
  apply closure_minimal ?_ (isClosed_tsupport χ)
  intro z hz
  by_contra hnot
  exact hz (locDerivativesZeroOutsideSupport χ hχ z hnot).2.1

private theorem locTransportSupportSubset {d : ℕ}
    (χ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    tsupport (GKEK.kineticTransport χ) ⊆ tsupport χ := by
  change closure (Function.support (GKEK.kineticTransport χ)) ⊆ tsupport χ
  apply closure_minimal ?_ (isClosed_tsupport χ)
  intro z hz
  by_contra hnot
  have hzero := locDerivativesZeroOutsideSupport χ hχ z hnot
  apply hz
  simp [GKEK.kineticTransport, hzero.2.1, hzero.2.2]

set_option linter.style.haveILetI false in
private theorem locWeightedDefectRegular {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    (hU : IsOpen U)
    (m : Measure {z : ℝ × GKEK.Phase d // z ∈ U})
    (hm : IsFiniteMeasureOnCompacts m)
    (χ : ℝ × GKEK.Phase d → ℝ)
    (hχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) :
    Measure.Regular (m.withDensity (fun z => ENNReal.ofReal (χ z.1))) := by
  letI localizationBaseFiniteOnCompacts : IsFiniteMeasureOnCompacts m := hm
  letI localizationSubtypeLocallyCompact :
      LocallyCompactSpace {z : ℝ × GKEK.Phase d // z ∈ U} := hU.locallyCompactSpace
  letI localizationBaseMeasureLocallyFinite : IsLocallyFiniteMeasure m :=
    inferInstance
  letI localizationSubtypeSecondCountable :
      SecondCountableTopology {z : ℝ × GKEK.Phase d // z ∈ U} := inferInstance
  letI localizationSubtypeWeaklyLocallyCompact :
      WeaklyLocallyCompactSpace {z : ℝ × GKEK.Phase d // z ∈ U} := inferInstance
  letI localizationSubtypeSigmaCompact :
      SigmaCompactSpace {z : ℝ × GKEK.Phase d // z ∈ U} := inferInstance
  apply locWithDensityRegular
  filter_upwards with z
  calc
    ENNReal.ofReal (χ z.1) ≤ ENNReal.ofReal 1 :=
      ENNReal.ofReal_le_ofReal (hχ z.1).2
    _ = 1 := by simp

private theorem locPreterminalSupportSubset {d : ℕ} {α : Type*}
    (χ : ℝ × GKEK.Phase d → ℝ) (F : ℝ × GKEK.Phase d → α)
    [Zero α] (hFχ : ∀ z, z ∉ tsupport χ → F z = 0)
    (hFt : ∀ z, 0 < z.1 → F z = 0) :
    tsupport F ⊆ tsupport χ ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ 0} := by
  have htime : IsClosed {z : ℝ × GKEK.Phase d | z.1 ≤ 0} :=
    isClosed_le continuous_fst continuous_const
  apply closure_minimal ?_ ((isClosed_tsupport χ).inter htime)
  intro z hz
  by_contra hnot
  have hzero : F z = 0 := by
    by_cases hχ : z ∈ tsupport χ
    · have ht : ¬ z.1 ≤ 0 := by
        intro ht
        exact hnot ⟨hχ, ht⟩
      exact hFt z (lt_of_not_ge ht)
    · exact hFχ z hχ
  exact hz (by simpa [Function.mem_support] using hzero)

private theorem locCutoffPastCompact {d : ℕ}
    (χ : ℝ × GKEK.Phase d → ℝ) (hχc : HasCompactSupport χ) :
    IsCompact (tsupport χ ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) := by
  rw [hasCompactSupport_def] at hχc
  have htime : IsClosed {z : ℝ × GKEK.Phase d | z.1 ≤ 0} :=
    isClosed_le continuous_fst continuous_const
  apply hχc.of_isClosed_subset
    ((isClosed_tsupport χ).inter htime) Set.inter_subset_left

private theorem locAmbientWeightedSupportSubset {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    (χ : ℝ × GKEK.Phase d → ℝ)
    (hUt : ∀ z ∈ U, z.1 < 0)
    (m : Measure {z : ℝ × GKEK.Phase d // z ∈ U}) :
    (Measure.map Subtype.val
      (m.withDensity (fun z => ENNReal.ofReal (χ z.1)))).support ⊆
      tsupport χ ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ 0} := by
  let K : Set (ℝ × GKEK.Phase d) :=
    tsupport χ ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ 0}
  have htime : IsClosed {z : ℝ × GKEK.Phase d | z.1 ≤ 0} :=
    isClosed_le continuous_fst continuous_const
  have hKclosed : IsClosed K := (isClosed_tsupport χ).inter htime
  have hval : Measurable (Subtype.val : {z : ℝ × GKEK.Phase d // z ∈ U} →
      ℝ × GKEK.Phase d) := continuous_subtype_val.measurable
  apply Measure.support_subset_of_isClosed hKclosed
  rw [mem_ae_iff]
  have hKmeas : MeasurableSet K := hKclosed.measurableSet
  have hpre : MeasurableSet (Subtype.val ⁻¹' K) := hval hKmeas
  have hcomp : MeasurableSet ((Subtype.val ⁻¹' K)ᶜ) := hpre.compl
  have hzero : ∀ z : {z : ℝ × GKEK.Phase d // z ∈ U},
      z ∉ Subtype.val ⁻¹' K → ENNReal.ofReal (χ z.1) = 0 := by
    intro z hz
    have ht : z.1.1 < 0 := hUt z.1 z.property
    have hχ : z.1 ∉ tsupport χ := by
      intro hχ
      exact hz ⟨hχ, ht.le⟩
    rw [image_eq_zero_of_notMem_tsupport hχ]
    simp
  have hzeroDensity :
      (m.withDensity (fun z => ENNReal.ofReal (χ z.1))) ((Subtype.val ⁻¹' K)ᶜ) = 0 := by
    rw [withDensity_apply _ hcomp]
    exact setLIntegral_eq_zero hcomp (fun z hz => hzero z hz)
  rw [Measure.map_apply hval (isOpen_compl_iff.mpr hKclosed).measurableSet]
  exact hzeroDensity

private theorem locOpenCenteredCylinder {d : ℕ} (R : ℝ) (hR : 0 < R) :
    IsOpen (GKEK.kineticOpenCylinder R hR
      (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0)) := by
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).1
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).2
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  have hcenter : (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0) =
      (0 : ℝ × GKEK.Phase d) := by
    ext <;> simp [locPhaseMkZero]
  rw [hcenter]
  let c : ℝ × GKEK.Phase d := 0
  simp only [GKEK.kineticOpenCylinder]
  change IsOpen {z : ℝ × GKEK.Phase d |
    c.1 - R ^ 2 < z.1 ∧ z.1 < c.1 ∧
      ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < R ^ 3 ∧
      ‖z.2.p - c.2.p‖ < R}
  have h1 : IsOpen {z : ℝ × GKEK.Phase d | c.1 - R ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {z : ℝ × GKEK.Phase d | z.1 < c.1} :=
    isOpen_lt continuous_fst continuous_const
  have hpos : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.q - c.2.q - (z.1 - c.1) • c.2.p := by
    fun_prop
  have hvel : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.p - c.2.p := by fun_prop
  have h3 : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < R ^ 3} :=
    isOpen_lt (continuous_norm.comp hpos) continuous_const
  have h4 : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - c.2.p‖ < R} :=
    isOpen_lt (continuous_norm.comp hvel) continuous_const
  simpa only [Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))

private theorem locMomentumPartialSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z p =>
    φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => z.1.2.q) := by
    have hq' : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
      change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
      exact WithLp.contDiff_ofLp.fst
    exact hq'.comp (by fun_prop)
  have hphase : ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      GKEK.Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp (hq.prodMk (by fun_prop))
  have ht : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => z.1.1) := by fun_prop
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (z.1.1, GKEK.Phase.mk z.1.2.q z.2)) := ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × GKEK.Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem locMomentumPartialEqGradP {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial φ i z = GKEK.gradP φ z i := by
  unfold GKEK.spacetimeMomentumPartial GKEK.gradP
  calc
    fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) =
        inner ℝ (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p) (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = _ := by rw [EuclideanSpace.inner_single_right]; simp

private theorem locMomentumPartialSupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  have hEq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext z
    unfold GKEK.spacetimeMomentumPartial
    exact locPSliceFDeriv φ z.1 z.2.q z.2.p (EuclideanSpace.single i 1)
      (by simpa [locPhaseMkQP] using hφ.differentiable (by norm_num) z)
  rw [hEq]
  exact tsupport_fderiv_apply_subset ℝ _

private theorem locPartialProductRule {d : ℕ}
    (χ φ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial
        (fun y => χ y * GKEK.spacetimeMomentumPartial φ i y) i z =
      χ z * GKEK.spacetimeMomentumPartial
          (fun y => GKEK.spacetimeMomentumPartial φ i y) i z +
        GKEK.spacetimeMomentumPartial χ i z *
          GKEK.spacetimeMomentumPartial φ i z := by
  let P : ℝ × GKEK.Phase d → ℝ := fun y =>
    GKEK.spacetimeMomentumPartial φ i y
  have hP : ContDiff ℝ ∞ P := locMomentumPartialSmooth φ hφ i
  have hχz : DifferentiableAt ℝ χ z := hχ.differentiable (by norm_num) z
  have hPz : DifferentiableAt ℝ P z := hP.differentiable (by norm_num) z
  have hχP : ContDiff ℝ ∞ (fun y => χ y * P y) := hχ.mul hP
  have hχPz : DifferentiableAt ℝ (fun y => χ y * P y) z :=
    hχP.differentiable (by norm_num) z
  have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := by
    exact Prod.ext rfl (locPhaseMkQP z.2)
  let v : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  calc
    GKEK.spacetimeMomentumPartial (fun y => χ y * P y) i z =
        fderiv ℝ (fun y => χ y * P y) z v := by
          unfold GKEK.spacetimeMomentumPartial
          exact (locPSliceFDeriv (fun y => χ y * P y) z.1 z.2.q z.2.p
            (EuclideanSpace.single i 1)
            (by simpa [hpoint] using hχPz))
    _ = χ z * fderiv ℝ P z v + P z * fderiv ℝ χ z v := by
      rw [fderiv_fun_mul hχz hPz]
      simp [v, smul_eq_mul]
    _ = χ z * GKEK.spacetimeMomentumPartial P i z +
          GKEK.spacetimeMomentumPartial χ i z * P z := by
      have hp : GKEK.spacetimeMomentumPartial P i z = fderiv ℝ P z v := by
        unfold GKEK.spacetimeMomentumPartial
        rw [locPSliceFDeriv P z.1 z.2.q z.2.p (EuclideanSpace.single i 1)
          (by simpa [hpoint] using hPz), hpoint]
      have hχ' : GKEK.spacetimeMomentumPartial χ i z = fderiv ℝ χ z v := by
        unfold GKEK.spacetimeMomentumPartial
        rw [locPSliceFDeriv χ z.1 z.2.q z.2.p (EuclideanSpace.single i 1)
          (by simpa [hpoint] using hχz), hpoint]
      rw [← hp, ← hχ']
      ring
    _ = _ := by simp [P]

private theorem locLapPPartialSum {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    GKEK.lapP φ z = ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z := by
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hp : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) :=
      contDiff_const.prodMk contDiff_id
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp hp
    exact contDiff_const.prodMk hphase
  have hf : ContDiff ℝ ∞ f := hφ.comp hmap
  have hsum : Δ f z.2.p = ∑ i : Fin d,
      fderiv ℝ (fun p : GKEK.Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z.2.p :=
      (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z.2.p
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  have hpartial (i : Fin d) :
      GKEK.spacetimeMomentumPartial
          (fun y => GKEK.spacetimeMomentumPartial φ i y) i z =
        fderiv ℝ (fun p : GKEK.Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
          z.2.p (EuclideanSpace.single i 1) := by
    unfold GKEK.spacetimeMomentumPartial
    rfl
  unfold GKEK.lapP
  change Δ f z.2.p = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hpartial i).symm

private theorem locLapPSupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    tsupport (GKEK.lapP φ) ⊆ tsupport φ := by
  change closure (Function.support (GKEK.lapP φ)) ⊆ tsupport φ
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  have hsum := locLapPPartialSum φ hφ z
  have hzero : ∀ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z = 0 := by
    intro i
    apply image_eq_zero_of_notMem_tsupport
    intro hi
    have hsecond := locMomentumPartialSupportSubset
      (fun y => GKEK.spacetimeMomentumPartial φ i y)
      (locMomentumPartialSmooth φ hφ i) i
    exact hnot ((hsecond.trans (locMomentumPartialSupportSubset φ hφ i)) hi)
  apply hz
  rw [hsum]
  simp [hzero]

private theorem locCoefficientOpNormBound {d : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (T : GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (hsym : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hquad : ∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ (T x) x ∧
      inner ℝ (T x) x ≤ Λ * ‖x‖ ^ 2) : ‖T‖ ≤ Λ := by
  have hSym : (T : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d).IsSymmetric := hsym
  rw [T.norm_eq_iSup_rayleighQuotient hSym]
  change (⨆ x : GKEK.Pos d, |T.rayleighQuotient x|) ≤ Λ
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hΛ
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hq : T.rayleighQuotient x = inner ℝ (T x) x / ‖x‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [hq]
  apply abs_le.mpr
  constructor
  · have hnonneg : 0 ≤ inner ℝ (T x) x / ‖x‖ ^ 2 :=
      div_nonneg (by nlinarith [(hquad x).1]) (le_of_lt hxnorm)
    nlinarith [hnonneg]
  · exact (div_le_iff₀ hxnorm).2 (hquad x).2

set_option linter.style.haveILetI false in
private theorem locAGLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume U G) :
    GKEK.LocallyMemLpOn volume U (fun z => A z (G z)) := by
  rcases hcoef with ⟨hlam, hlamΛ, hAmeas, _hBmeas, _hSmeas, hcoeffAE, _hSbound⟩
  have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
  have hcoeffA : ∀ᵐ z ∂volume, ‖A z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact locCoefficientOpNormBound hlam hΛ0 (A z) hz.1
      (fun x => hz.2.1 x)
  intro K hK hKU
  have hGmem : MemLp G (2 : ℝ≥0∞) (volume.restrict K) := hG K hK hKU
  have hcoeffAK : ∀ᵐ z ∂(volume.restrict K), ‖A z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hcoeffA.mono fun z hz _ => hz)
  have hAMem : MemLp A ⊤ (volume.restrict K) := by
    letI locCoefficientRestrictFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_top_of_bound hAmeas.aestronglyMeasurable Λ hcoeffAK
  have hAGmeas : AEStronglyMeasurable (fun z => A z (G z)) (volume.restrict K) := by
    exact (ContinuousLinearMap.apply ℝ (GKEK.Pos d)).flip.aestronglyMeasurable_comp₂
      hAMem.aestronglyMeasurable hGmem.aestronglyMeasurable
  have hAGnorm : MemLp (fun z => ‖A z‖ * ‖G z‖) (2 : ℝ≥0∞)
      (volume.restrict K) := hAMem.norm.mul hGmem.norm
  have hAGmem : MemLp (fun z => A z (G z)) (2 : ℝ≥0∞)
      (volume.restrict K) := by
    apply hAGnorm.of_le hAGmeas
    filter_upwards with z
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      ContinuousLinearMap.le_opNorm (A z) (G z)
  exact hAGmem

private theorem locCoordinateMemLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume U G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume U (fun z => G z i) := by
  intro K hK hKU
  have hGK := hG K hK hKU
  change MemLp (fun z => (EuclideanSpace.proj (𝕜 := ℝ) i) (G z))
    (2 : ℝ≥0∞) (volume.restrict K)
  exact hGK.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

private theorem locPartialCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) : HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  apply hφ.2.of_isClosed_subset (isClosed_tsupport _)
  exact locMomentumPartialSupportSubset φ hφ.1 i

private theorem locIntegrableFinsetSum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x => ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (g i) μ := fun i hi => hg i (by simp [hi])
    have hhead : Integrable (g a) μ := hg a (by simp [ha])
    convert hhead.add (ih htail) using 1
    ext x
    simp [Finset.sum_insert, ha]

private theorem locIntegralFinsetSum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (g i) μ := fun i hi => hg i (by simp [hi])
    have hhead : Integrable (g a) μ := hg a (by simp [ha])
    calc
      ∫ x, (∑ i ∈ insert a s, g i x) ∂μ =
          ∫ x, (g a x + ∑ i ∈ s, g i x) ∂μ := by
            congr 1
            ext x
            simp [Finset.sum_insert, ha]
      _ = ∫ x, g a x ∂μ + ∫ x, (∑ i ∈ s, g i x) ∂μ :=
            integral_add hhead (locIntegrableFinsetSum s g htail)
      _ = ∫ x, g a x ∂μ + ∑ i ∈ s, ∫ x, g i x ∂μ := by rw [ih htail]
      _ = ∑ i ∈ insert a s, ∫ x, g i x ∂μ := by simp [Finset.sum_insert, ha]

private theorem locInnerCoordinateSum {d : ℕ} (x y : GKEK.Pos d) :
    inner ℝ x y = ∑ i : Fin d, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem locFDerivProductRule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x v : E) :
    fderiv ℝ (fun y => f y * g y) x v =
      f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
  rw [fderiv_fun_mul (hf.differentiable (by norm_num) x)
    (hg.differentiable (by norm_num) x)]
  simp [smul_eq_mul]

private theorem locScalarProductPartialRule {d : ℕ}
    (χ φ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial (fun y => χ y * φ y) i z =
      χ z * GKEK.spacetimeMomentumPartial φ i z +
        GKEK.spacetimeMomentumPartial χ i z * φ z := by
  let v : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl (locPhaseMkQP z.2)
  have hp : GKEK.spacetimeMomentumPartial φ i z = fderiv ℝ φ z v := by
    unfold GKEK.spacetimeMomentumPartial
    rw [locPSliceFDeriv φ z.1 z.2.q z.2.p (EuclideanSpace.single i 1)
      (by simpa [hpoint] using hφ.differentiable (by norm_num) z), hpoint]
  have hχ' : GKEK.spacetimeMomentumPartial χ i z = fderiv ℝ χ z v := by
    unfold GKEK.spacetimeMomentumPartial
    rw [locPSliceFDeriv χ z.1 z.2.q z.2.p (EuclideanSpace.single i 1)
      (by simpa [hpoint] using hχ.differentiable (by norm_num) z), hpoint]
  calc
    _ = fderiv ℝ (fun y => χ y * φ y) z v := by
      unfold GKEK.spacetimeMomentumPartial
      rw [locPSliceFDeriv (fun y => χ y * φ y) z.1 z.2.q z.2.p
        (EuclideanSpace.single i 1)
        (by simpa [hpoint] using (hχ.mul hφ).differentiable (by norm_num) z), hpoint]
    _ = _ := by
      rw [locFDerivProductRule χ φ hχ hφ z v, hp, hχ']
      ring

private theorem locGradPProductRule {d : ℕ}
    (χ φ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun y => χ y * φ y) z =
      χ z • GKEK.gradP φ z + φ z • GKEK.gradP χ z := by
  ext i
  rw [← locMomentumPartialEqGradP (fun y => χ y * φ y) i z,
    locScalarProductPartialRule χ φ hχ hφ i z,
    locMomentumPartialEqGradP φ i z, locMomentumPartialEqGradP χ i z]
  simp [smul_eq_mul]
  ring

private theorem locGradQCoordinateDerivative {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradQ φ z i =
      fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
  unfold GKEK.gradQ
  rw [locGradientCoordinate]
  exact locQSliceFDeriv φ z.1 z.2.q z.2.p (EuclideanSpace.single i 1)
    (by simpa [locPhaseMkQP] using hφ.differentiable (by norm_num) z)

private theorem locGradQProductRule {d : ℕ}
    (χ φ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    GKEK.gradQ (fun y => χ y * φ y) z =
      χ z • GKEK.gradQ φ z + φ z • GKEK.gradQ χ z := by
  ext i
  rw [locGradQCoordinateDerivative (fun y => χ y * φ y) (hχ.mul hφ) z i,
    locFDerivProductRule χ φ hχ hφ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0),
    ← locGradQCoordinateDerivative φ hφ z i,
    ← locGradQCoordinateDerivative χ hχ z i]
  simp [smul_eq_mul]

private theorem locDTContDiff {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (GKEK.dT φ) := by
  let v : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk 0 0)
  have hf : ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => fderiv ℝ φ z.1 z.2) := by
    simpa using hφ.contDiff_fderiv_apply (m := ∞) (by simp)
  have hmap : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (z, v)) := by fun_prop
  have hcomp := hf.comp hmap
  have heq : GKEK.dT φ = fun z => fderiv ℝ φ z v := by
    funext z
    exact locTimeFDeriv φ hφ z
  rw [heq]
  exact hcomp

private theorem locPhasePMomentumContDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p i) := by
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hp

private theorem locGradQComponentContDiff {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.gradQ φ z i) := by
  let v : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
  have hf : ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => fderiv ℝ φ z.1 z.2) := by
    simpa using hφ.contDiff_fderiv_apply (m := ∞) (by simp)
  have hmap : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (z, v)) := by fun_prop
  have hcomp := hf.comp hmap
  have heq : (fun z => GKEK.gradQ φ z i) = fun z => fderiv ℝ φ z v := by
    funext z
    exact locGradQCoordinateDerivative φ hφ z i
  rw [heq]
  exact hcomp

private theorem locTransportContDiff {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.kineticTransport φ) := by
  have hsum : GKEK.kineticTransport φ = fun z =>
      GKEK.dT φ z + ∑ i : Fin d, z.2.p i * GKEK.gradQ φ z i := by
    funext z
    simp [GKEK.kineticTransport, locInnerCoordinateSum]
  rw [hsum]
  have hterm (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d => z.2.p i * GKEK.gradQ φ z i) :=
    (locPhasePMomentumContDiff i).mul (locGradQComponentContDiff φ hφ i)
  have hsum' : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d => ∑ i ∈ Finset.univ,
        z.2.p i * GKEK.gradQ φ z i) :=
    ContDiff.sum (fun i _ => hterm i)
  have hsum'' : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d => ∑ i : Fin d,
        z.2.p i * GKEK.gradQ φ z i) := by simpa using hsum'
  exact (locDTContDiff φ hφ).add hsum''

private theorem locTimeProductRule {d : ℕ}
    (χ φ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    GKEK.dT (fun y => χ y * φ y) z =
      χ z * GKEK.dT φ z + φ z * GKEK.dT χ z := by
  let v : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk 0 0)
  rw [locTimeFDeriv (fun y => χ y * φ y) (hχ.mul hφ) z,
    locFDerivProductRule χ φ hχ hφ z v,
    ← locTimeFDeriv φ hφ z, ← locTimeFDeriv χ hχ z]

private theorem locKineticTransportProductRule {d : ℕ}
    (χ φ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun y => χ y * φ y) z =
      χ z * GKEK.kineticTransport φ z + φ z * GKEK.kineticTransport χ z := by
  unfold GKEK.kineticTransport
  rw [locTimeProductRule χ φ hχ hφ z, locGradQProductRule χ φ hχ hφ z]
  simp [inner_add_right, inner_smul_right]
  ring

private theorem locInnerMulCompact {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    (F V : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hF : GKEK.LocallyMemLpOn volume U F)
    (hV : ∀ i : Fin d,
      ContDiff ℝ ∞ (fun z => V z i) ∧ HasCompactSupport (fun z => V z i) ∧
        tsupport (fun z => V z i) ⊆ U) :
    IntegrableOn (fun z => inner ℝ (F z) (V z)) U volume := by
  have hcoord (i : Fin d) :
      IntegrableOn (fun z => F z i * V z i) U volume := by
    exact locIntegrableMulCompact (f := fun z => F z i) (ψ := fun z => V z i)
      (locCoordinateMemLp F hF i) (hV i).1 (hV i).2.1 (hV i).2.2
  have hsum : IntegrableOn
      (fun z => ∑ i : Fin d, F z i * V z i) U volume := by
    apply locIntegrableFinsetSum Finset.univ
    intro i hi
    exact hcoord i
  have hEq : (fun z => inner ℝ (F z) (V z)) =
      fun z => ∑ i : Fin d, F z i * V z i := by
    funext z
    exact locInnerCoordinateSum (F z) (V z)
  rw [hEq]
  exact hsum

private theorem locWeakLapProduct {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    (f : ℝ × GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (χ φ : ℝ × GKEK.Phase d → ℝ)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f g)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) :
    -∫ z in U, χ z * f z * GKEK.lapP φ z ∂volume =
      ∫ z in U, χ z * inner ℝ (g z) (GKEK.gradP φ z) +
        f z * inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z) ∂volume := by
  let first (i : Fin d) : ℝ × GKEK.Phase d → ℝ :=
    fun z => GKEK.spacetimeMomentumPartial φ i z
  let second (i : Fin d) : ℝ × GKEK.Phase d → ℝ :=
    fun z => GKEK.spacetimeMomentumPartial (first i) i z
  let dχ (i : Fin d) : ℝ × GKEK.Phase d → ℝ :=
    fun z => GKEK.spacetimeMomentumPartial χ i z
  let test (i : Fin d) : ℝ × GKEK.Phase d → ℝ :=
    fun z => χ z * first i z
  let IA (i : Fin d) : ℝ :=
    ∫ z in U, χ z * f z * second i z ∂volume
  let IB (i : Fin d) : ℝ :=
    ∫ z in U, f z * (dχ i z * first i z) ∂volume
  let IC (i : Fin d) : ℝ :=
    ∫ z in U, g z i * (χ z * first i z) ∂volume
  have hfloc : GKEK.LocallyMemLpOn volume U f := hweak.2.2.1
  have hgloc : GKEK.LocallyMemLpOn volume U g := hweak.2.2.2.1
  have hfirstSmooth (i : Fin d) : ContDiff ℝ ∞ (first i) :=
    locMomentumPartialSmooth φ hφ.1 i
  have hfirstSupport (i : Fin d) : tsupport (first i) ⊆ tsupport φ :=
    locMomentumPartialSupportSubset φ hφ.1 i
  have hfirstCompact (i : Fin d) : HasCompactSupport (first i) :=
    locPartialCompact φ hφ i
  have hsecondSmooth (i : Fin d) : ContDiff ℝ ∞ (second i) :=
    locMomentumPartialSmooth (first i) (hfirstSmooth i) i
  have hsecondSupport (i : Fin d) : tsupport (second i) ⊆ tsupport φ :=
    (locMomentumPartialSupportSubset (first i) (hfirstSmooth i) i).trans
      (hfirstSupport i)
  have hsecondCompact (i : Fin d) : HasCompactSupport (second i) :=
    hφ.2.of_isClosed_subset (isClosed_tsupport _) (hsecondSupport i)
  have hdχSmooth (i : Fin d) : ContDiff ℝ ∞ (dχ i) :=
    locMomentumPartialSmooth χ hχ i
  have htestSmooth (i : Fin d) : ContDiff ℝ ∞ (test i) :=
    hχ.mul (hfirstSmooth i)
  have htestCompact (i : Fin d) : HasCompactSupport (test i) := hχc.mul_right
  have htestSupport (i : Fin d) : tsupport (test i) ⊆ U := by
    exact (tsupport_mul_subset_right (f := χ) (g := first i)).trans
      (hfirstSupport i |>.trans hφU)
  have htestPartialSmooth (i : Fin d) :
      ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial (test i) i z) :=
    locMomentumPartialSmooth (test i) (htestSmooth i) i
  have htestPartialSupport (i : Fin d) :
      tsupport (fun z => GKEK.spacetimeMomentumPartial (test i) i z) ⊆ U :=
    (locMomentumPartialSupportSubset (test i) (htestSmooth i) i).trans (htestSupport i)
  have htestPartialCompact (i : Fin d) :
      HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial (test i) i z) :=
    htestCompact i |>.of_isClosed_subset (isClosed_tsupport _)
      (locMomentumPartialSupportSubset (test i) (htestSmooth i) i)
  have hAInt (i : Fin d) :
      IntegrableOn (fun z => χ z * f z * second i z) U volume := by
    have hi := locIntegrableMulCompact (f := f) (ψ := fun z => χ z * second i z)
      hfloc (hχ.mul (hsecondSmooth i)) hχc.mul_right
      ((tsupport_mul_subset_right (f := χ) (g := second i)).trans
        (hsecondSupport i |>.trans hφU))
    simpa [mul_assoc, mul_left_comm, mul_comm] using hi
  have hBMultiplier (i : Fin d) : ContDiff ℝ ∞ (fun z => dχ i z * first i z) :=
    (hdχSmooth i).mul (hfirstSmooth i)
  have hBCompact (i : Fin d) : HasCompactSupport (fun z => dχ i z * first i z) :=
    hfirstCompact i |>.mul_left
  have hBSupport (i : Fin d) : tsupport (fun z => dχ i z * first i z) ⊆ U := by
    exact (tsupport_mul_subset_right (f := dχ i) (g := first i)).trans
      (hfirstSupport i |>.trans hφU)
  have hBInt (i : Fin d) :
      IntegrableOn (fun z => f z * (dχ i z * first i z)) U volume :=
    locIntegrableMulCompact (f := f) (ψ := fun z => dχ i z * first i z)
      hfloc (hBMultiplier i) (hBCompact i) (hBSupport i)
  have hCInt (i : Fin d) :
      IntegrableOn (fun z => g z i * (χ z * first i z)) U volume := by
    have hgi : GKEK.LocallyMemLpOn volume U (fun z => g z i) :=
      locCoordinateMemLp g hgloc i
    exact locIntegrableMulCompact (f := fun z => g z i) (ψ := test i)
      hgi (htestSmooth i) (htestCompact i) (htestSupport i)
  have hWInt (i : Fin d) :
      IntegrableOn
        (fun z => f z * GKEK.spacetimeMomentumPartial (test i) i z) U volume :=
    locIntegrableMulCompact (f := f)
      (ψ := fun z => GKEK.spacetimeMomentumPartial (test i) i z)
      hfloc (htestPartialSmooth i) (htestPartialCompact i) (htestPartialSupport i)
  have hcomponent (i : Fin d) : IA i + IB i = -IC i := by
    have hweakEq := hweak.2.2.2.2 (test i)
      ⟨htestSmooth i, htestCompact i⟩ (htestSupport i) i
    have hdecomp :
        ∫ z in U, f z * GKEK.spacetimeMomentumPartial (test i) i z ∂volume =
          IA i + IB i := by
      calc
        _ = ∫ z in U,
            (χ z * f z * second i z + f z * (dχ i z * first i z)) ∂volume := by
              apply integral_congr_ae
              filter_upwards with z
              have hp := locPartialProductRule χ φ hχ hφ.1 i z
              dsimp [test, first, second, dχ]
              rw [hp]
              ring
        _ = IA i + IB i := by
              simp only [IA, IB]
              rw [integral_add (hAInt i) (hBInt i)]
    dsimp [IC, test, first] at hweakEq
    rw [hdecomp] at hweakEq
    dsimp [IA, IB, IC]
    linarith
  have hsumComponent :
      (∑ i : Fin d, IA i) + (∑ i : Fin d, IB i) =
        -(∑ i : Fin d, IC i) := by
    calc
      _ = ∑ i : Fin d, (IA i + IB i) := by rw [Finset.sum_add_distrib]
      _ = ∑ i : Fin d, -IC i := Finset.sum_congr rfl (fun i _ => hcomponent i)
      _ = -(∑ i : Fin d, IC i) := by rw [Finset.sum_neg_distrib]
  have hsumA :
      (∑ i : Fin d, IA i) =
        ∫ z in U, χ z * f z * GKEK.lapP φ z ∂volume := by
    have hsumInt := locIntegralFinsetSum Finset.univ
      (fun i z => χ z * f z * second i z)
      (by intro i hi; change Integrable _ (volume.restrict U); exact hAInt i)
    calc
      _ = ∫ z in U, ∑ i : Fin d, χ z * f z * second i z ∂volume := by
        exact hsumInt.symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [locLapPPartialSum φ hφ.1 z]
        simp [second, first, Finset.mul_sum, mul_left_comm, mul_comm]
  have hsumB :
      (∑ i : Fin d, IB i) =
        ∫ z in U, f z * inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z) ∂volume := by
    have hsumInt := locIntegralFinsetSum Finset.univ
      (fun i z => f z * (dχ i z * first i z))
      (by intro i hi; change Integrable _ (volume.restrict U); exact hBInt i)
    calc
      _ = ∫ z in U, ∑ i : Fin d, f z * (dχ i z * first i z) ∂volume := hsumInt.symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [locInnerCoordinateSum]
        simp [dχ, first, locMomentumPartialEqGradP, Finset.mul_sum]
  have hsumC :
      (∑ i : Fin d, IC i) =
        ∫ z in U, χ z * inner ℝ (g z) (GKEK.gradP φ z) ∂volume := by
    have hsumInt := locIntegralFinsetSum Finset.univ
      (fun i z => g z i * (χ z * first i z))
      (by intro i hi; change Integrable _ (volume.restrict U); exact hCInt i)
    calc
      _ = ∫ z in U, ∑ i : Fin d, g z i * (χ z * first i z) ∂volume := hsumInt.symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [locInnerCoordinateSum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [first, locMomentumPartialEqGradP]
        ring
  have hfluxInt : IntegrableOn
      (fun z => χ z * inner ℝ (g z) (GKEK.gradP φ z)) U volume := by
    have hsumInt := locIntegrableFinsetSum Finset.univ
      (fun i z => g z i * (χ z * first i z))
      (by intro i hi; change Integrable _ (volume.restrict U); exact hCInt i)
    apply hsumInt.congr
    filter_upwards with z
    rw [locInnerCoordinateSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [first, locMomentumPartialEqGradP]
    ring
  have hcrossInt : IntegrableOn
      (fun z => f z * inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z)) U volume := by
    have hsumInt := locIntegrableFinsetSum Finset.univ
      (fun i z => f z * (dχ i z * first i z))
      (by intro i hi; change Integrable _ (volume.restrict U); exact hBInt i)
    apply hsumInt.congr
    filter_upwards with z
    rw [locInnerCoordinateSum]
    simp [dχ, first, locMomentumPartialEqGradP, Finset.mul_sum]
  calc
    -∫ z in U, χ z * f z * GKEK.lapP φ z ∂volume = -(∑ i : Fin d, IA i) := by
      rw [hsumA]
    _ = (∑ i : Fin d, IB i) + (∑ i : Fin d, IC i) := by linarith [hsumComponent]
    _ = ∫ z in U,
          χ z * inner ℝ (g z) (GKEK.gradP φ z) +
            f z * inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z) ∂volume := by
      rw [hsumB, hsumC]
      rw [integral_add hfluxInt hcrossInt]
      ring

private theorem locLapPContDiff {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.lapP φ) := by
  have hterm (i : Fin d) : ContDiff ℝ ∞
      (fun z => GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z) :=
    locMomentumPartialSmooth (fun y => GKEK.spacetimeMomentumPartial φ i y)
      (locMomentumPartialSmooth φ hφ i) i
  have hsum : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d => ∑ i : Fin d,
        GKEK.spacetimeMomentumPartial
          (fun y => GKEK.spacetimeMomentumPartial φ i y) i z) := by
    have hsum' : ContDiff ℝ ∞
        (fun z : ℝ × GKEK.Phase d => ∑ i ∈ Finset.univ,
          GKEK.spacetimeMomentumPartial
            (fun y => GKEK.spacetimeMomentumPartial φ i y) i z) :=
      ContDiff.sum (fun i _ => hterm i)
    simpa using hsum'
  have heq : GKEK.lapP φ = fun z => ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z := by
    funext z
    exact locLapPPartialSum φ hφ z
  rw [heq]
  exact hsum

private theorem locGradientCrossSmooth {d : ℕ}
    (χ φ : ℝ × GKEK.Phase d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun z => inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z)) := by
  have hterm (i : Fin d) : ContDiff ℝ ∞
      (fun z => GKEK.spacetimeMomentumPartial χ i z *
        GKEK.spacetimeMomentumPartial φ i z) :=
    (locMomentumPartialSmooth χ hχ i).mul (locMomentumPartialSmooth φ hφ i)
  have hsum : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial χ i z *
        GKEK.spacetimeMomentumPartial φ i z) := by
    have hsum' : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        ∑ i ∈ Finset.univ, GKEK.spacetimeMomentumPartial χ i z *
          GKEK.spacetimeMomentumPartial φ i z) := ContDiff.sum (fun i _ => hterm i)
    simpa using hsum'
  have heq : (fun z => inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z)) =
      fun z => ∑ i : Fin d,
        GKEK.spacetimeMomentumPartial χ i z * GKEK.spacetimeMomentumPartial φ i z := by
    funext z
    rw [locInnerCoordinateSum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [locMomentumPartialEqGradP, locMomentumPartialEqGradP]
  rw [heq]
  exact hsum

private theorem locGradientCrossSupportSubset {d : ℕ}
    (χ φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    tsupport (fun z => inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z)) ⊆ tsupport φ := by
  change closure (Function.support
    (fun z => inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z))) ⊆ tsupport φ
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  have hgrad : GKEK.gradP φ z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzgrad
    exact hnot ((locGradPSupportSubset φ hφ) hzgrad)
  apply hz
  simp [hgrad]

private theorem locLocalizedEquation {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    (f : ℝ × GKEK.Phase d → ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (m : Measure {z : ℝ × GKEK.Phase d // z ∈ U})
    (χ : ℝ × GKEK.Phase d → ℝ)
    (lam Λ : ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hweak : GKEK.WeakSubsolutionWithGradient U A B S f g)
    (hEquation : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ U →
      IntegrableOn (fun z => f z * GKEK.kineticTransport ψ z) U volume ∧
      IntegrableOn (fun z => inner ℝ (A z (g z)) (GKEK.gradP ψ z)) U volume ∧
      IntegrableOn (fun z => (inner ℝ (B z) (g z) + S z) * ψ z) U volume ∧
      Integrable (fun z : {z : ℝ × GKEK.Phase d // z ∈ U} => ψ z.1) m ∧
      -∫ z in U, f z * GKEK.kineticTransport ψ z ∂volume =
        -∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP ψ z) ∂volume +
          ∫ z in U, (inner ℝ (B z) (g z) + S z) * ψ z ∂volume -
            ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, ψ z.1 ∂m)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχnonneg : ∀ z, 0 ≤ χ z)
    (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.1 < 0)
    (m₀ : Measure {z : ℝ × GKEK.Phase d // z ∈ U})
    (hm₀ : m₀ = m.withDensity (fun z => ENNReal.ofReal (χ z.1))) :
    ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      tsupport φ ⊆ U ∩ {z : ℝ × GKEK.Phase d | z.1 < 0} →
      ∫ z in U, χ z * f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z in U,
            inner ℝ
              (if z.1 < 0 then
                χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (g z)) -
                  f z • GKEK.gradP χ z
              else 0) (GKEK.gradP φ z) ∂volume +
          ∫ z in U,
            (if z.1 < 0 then
              -inner ℝ (A z (g z)) (GKEK.gradP χ z) +
                χ z * inner ℝ (B z) (g z) + χ z * S z +
                  f z * GKEK.kineticTransport χ z
            else 0) * φ z ∂volume -
          ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m₀ := by
  intro φ hφ hφsupport
  let ψ : ℝ × GKEK.Phase d → ℝ := fun z => χ z * φ z
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact hχ.mul hφ.1
  have hψcompact : HasCompactSupport ψ := by
    dsimp [ψ]
    exact hχc.mul_right
  have hψsupport : tsupport ψ ⊆ U := by
    exact (tsupport_mul_subset_right (f := χ) (g := φ)).trans
      (hφsupport.trans Set.inter_subset_left)
  have hdef := hEquation ψ ⟨hψsmooth, hψcompact⟩ hψsupport
  have hfloc : GKEK.LocallyMemLpOn volume U f := hweak.1.2.2.1
  have hgloc : GKEK.LocallyMemLpOn volume U g := hweak.1.2.2.2.1
  have hTφsmooth : ContDiff ℝ ∞ (GKEK.kineticTransport φ) :=
    locTransportContDiff φ hφ.1
  have hTφsupport : tsupport (GKEK.kineticTransport φ) ⊆ tsupport φ :=
    locTransportSupportSubset φ hφ.1
  have hTφcompact : HasCompactSupport (GKEK.kineticTransport φ) :=
    hφ.2.of_isClosed_subset (isClosed_tsupport _) hTφsupport
  have hTχsmooth : ContDiff ℝ ∞ (GKEK.kineticTransport χ) :=
    locTransportContDiff χ hχ
  have hTχsupport : tsupport (GKEK.kineticTransport χ) ⊆ tsupport χ :=
    locTransportSupportSubset χ hχ
  have hTfirstSmooth : ContDiff ℝ ∞ (fun z => χ z * GKEK.kineticTransport φ z) :=
    hχ.mul hTφsmooth
  have hTfirstCompact : HasCompactSupport
      (fun z => χ z * GKEK.kineticTransport φ z) := hχc.mul_right
  have hTfirstSupport : tsupport (fun z => χ z * GKEK.kineticTransport φ z) ⊆ U := by
    exact (tsupport_mul_subset_right (f := χ) (g := GKEK.kineticTransport φ)).trans
      (hTφsupport.trans (hφsupport.trans Set.inter_subset_left))
  have hTfirst : IntegrableOn (fun z => f z * (χ z * GKEK.kineticTransport φ z)) U volume :=
    locIntegrableMulCompact f _ hfloc hTfirstSmooth hTfirstCompact hTfirstSupport
  have hTsecondSmooth : ContDiff ℝ ∞ (fun z => φ z * GKEK.kineticTransport χ z) :=
    hφ.1.mul hTχsmooth
  have hTsecondCompact : HasCompactSupport
      (fun z => φ z * GKEK.kineticTransport χ z) := hφ.2.mul_right
  have hTsecondSupport : tsupport (fun z => φ z * GKEK.kineticTransport χ z) ⊆ U := by
    exact (tsupport_mul_subset_left (f := φ) (g := GKEK.kineticTransport χ)).trans
      (hφsupport.trans Set.inter_subset_left)
  have hTsecond : IntegrableOn (fun z => f z * (φ z * GKEK.kineticTransport χ z)) U volume :=
    locIntegrableMulCompact f _ hfloc hTsecondSmooth hTsecondCompact hTsecondSupport
  have hTsplit :
      ∫ z in U, f z * GKEK.kineticTransport ψ z ∂volume =
        ∫ z in U, f z * (χ z * GKEK.kineticTransport φ z) ∂volume +
          ∫ z in U, f z * (φ z * GKEK.kineticTransport χ z) ∂volume := by
    calc
      _ = ∫ z in U,
          f z * (χ z * GKEK.kineticTransport φ z +
            φ z * GKEK.kineticTransport χ z) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [locKineticTransportProductRule χ φ hχ hφ.1 z]
      _ = ∫ z in U,
          (f z * (χ z * GKEK.kineticTransport φ z) +
            f z * (φ z * GKEK.kineticTransport χ z)) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          ring
      _ = _ := by rw [integral_add hTfirst hTsecond]
  have hAGloc : GKEK.LocallyMemLpOn volume U (fun z => A z (g z)) := by
    exact locAGLocallyMemLp U lam Λ A B S hcoef g hgloc
  have hVχφ (i : Fin d) :
      ContDiff ℝ ∞ (fun z => (χ z • GKEK.gradP φ z) i) ∧
      HasCompactSupport (fun z => (χ z • GKEK.gradP φ z) i) ∧
      tsupport (fun z => (χ z • GKEK.gradP φ z) i) ⊆ U := by
    have heq : (fun z => (χ z • GKEK.gradP φ z) i) =
        fun z => χ z * GKEK.spacetimeMomentumPartial φ i z := by
      funext z
      simp [smul_eq_mul, locMomentumPartialEqGradP]
    rw [heq]
    refine ⟨hχ.mul (locMomentumPartialSmooth φ hφ.1 i), hχc.mul_right, ?_⟩
    exact (tsupport_mul_subset_right (f := χ)
      (g := fun z => GKEK.spacetimeMomentumPartial φ i z)).trans
        ((locMomentumPartialSupportSubset φ hφ.1 i).trans
          (hφsupport.trans Set.inter_subset_left))
  have hVφχ (i : Fin d) :
      ContDiff ℝ ∞ (fun z => (φ z • GKEK.gradP χ z) i) ∧
      HasCompactSupport (fun z => (φ z • GKEK.gradP χ z) i) ∧
      tsupport (fun z => (φ z • GKEK.gradP χ z) i) ⊆ U := by
    have heq : (fun z => (φ z • GKEK.gradP χ z) i) =
        fun z => φ z * GKEK.spacetimeMomentumPartial χ i z := by
      funext z
      simp [smul_eq_mul, locMomentumPartialEqGradP]
    rw [heq]
    refine ⟨hφ.1.mul (locMomentumPartialSmooth χ hχ i), hφ.2.mul_right, ?_⟩
    exact (tsupport_mul_subset_left (f := φ)
      (g := fun z => GKEK.spacetimeMomentumPartial χ i z)).trans
        (hφsupport.trans Set.inter_subset_left)
  have hfluxFirst := locInnerMulCompact
    (F := fun z => A z (g z)) (V := fun z => χ z • GKEK.gradP φ z) hAGloc hVχφ
  have hfluxSecond := locInnerMulCompact
    (F := fun z => A z (g z)) (V := fun z => φ z • GKEK.gradP χ z) hAGloc hVφχ
  have hfluxSplit :
      ∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP ψ z) ∂volume =
        ∫ z in U, χ z * inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume +
          ∫ z in U, φ z * inner ℝ (A z (g z)) (GKEK.gradP χ z) ∂volume := by
    calc
      _ = ∫ z in U,
          inner ℝ (A z (g z))
            (χ z • GKEK.gradP φ z + φ z • GKEK.gradP χ z) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [locGradPProductRule χ φ hχ hφ.1 z]
      _ = ∫ z in U,
          (inner ℝ (A z (g z)) (χ z • GKEK.gradP φ z) +
            inner ℝ (A z (g z)) (φ z • GKEK.gradP χ z)) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          simp [inner_add_right]
      _ = _ := by
          rw [integral_add hfluxFirst hfluxSecond]
          have hfirstEq : ∀ᵐ z ∂volume.restrict U,
              inner ℝ (A z (g z)) (χ z • GKEK.gradP φ z) =
                χ z * inner ℝ (A z (g z)) (GKEK.gradP φ z) := by
            filter_upwards with z
            simp [inner_smul_right]
          have hsecondEq : ∀ᵐ z ∂volume.restrict U,
              inner ℝ (A z (g z)) (φ z • GKEK.gradP χ z) =
                φ z * inner ℝ (A z (g z)) (GKEK.gradP χ z) := by
            filter_upwards with z
            simp [inner_smul_right]
          rw [integral_congr_ae hfirstEq, integral_congr_ae hsecondEq]
  have hlower :
      ∫ z in U, (inner ℝ (B z) (g z) + S z) * ψ z ∂volume =
        ∫ z in U, (χ z * inner ℝ (B z) (g z) + χ z * S z) * φ z ∂volume := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [ψ]
    ring
  have hdensity : Measurable (fun z : {z : ℝ × GKEK.Phase d // z ∈ U} =>
      ENNReal.ofReal (χ z.1)) :=
    ENNReal.measurable_ofReal.comp (hχ.continuous.measurable.comp
      continuous_subtype_val.measurable)
  have hmeasure :
      ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m₀ =
        ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, χ z.1 * φ z.1 ∂m := by
    rw [hm₀, integral_withDensity_eq_integral_toReal_smul hdensity
      (by filter_upwards with z; exact ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (hχnonneg z.1)]
    simp [smul_eq_mul]
  have hdefEq := hdef.2.2.2.2
  dsimp [ψ] at hdefEq
  rw [hTsplit, hfluxSplit, hlower, ← hmeasure] at hdefEq
  have hLap := locWeakLapProduct f g χ φ hweak.1 hχ hχc hφ
    (hφsupport.trans Set.inter_subset_left)
  have hLapSmooth : ContDiff ℝ ∞ (GKEK.lapP φ) := locLapPContDiff φ hφ.1
  have hLapSupport : tsupport (GKEK.lapP φ) ⊆ U :=
    (locLapPSupportSubset φ hφ.1).trans (hφsupport.trans Set.inter_subset_left)
  have hLapMultiplierSmooth : ContDiff ℝ ∞ (fun z => χ z * GKEK.lapP φ z) :=
    hχ.mul hLapSmooth
  have hLapMultiplierCompact : HasCompactSupport
      (fun z => χ z * GKEK.lapP φ z) := hχc.mul_right
  have hLapMultiplierSupport : tsupport (fun z => χ z * GKEK.lapP φ z) ⊆ U := by
    exact (tsupport_mul_subset_right (f := χ) (g := GKEK.lapP φ)).trans hLapSupport
  have hLapBase : IntegrableOn
      (fun z => f z * (χ z * GKEK.lapP φ z)) U volume :=
    locIntegrableMulCompact f _ hfloc hLapMultiplierSmooth hLapMultiplierCompact
      hLapMultiplierSupport
  have hLapInt : IntegrableOn
      (fun z => χ z * f z * GKEK.lapP φ z) U volume := by
    apply hLapBase.congr
    filter_upwards with z
    ring
  have hCrossSmooth : ContDiff ℝ ∞
      (fun z => inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z)) :=
    locGradientCrossSmooth χ φ hχ hφ.1
  have hCrossSupport : tsupport
      (fun z => inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z)) ⊆ U :=
    (locGradientCrossSupportSubset χ φ hφ.1).trans
      (hφsupport.trans Set.inter_subset_left)
  have hCrossCompact : HasCompactSupport
      (fun z => inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z)) :=
    hφ.2.of_isClosed_subset (isClosed_tsupport _) (locGradientCrossSupportSubset χ φ hφ.1)
  have hCrossInt : IntegrableOn
      (fun z => f z * inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z)) U volume :=
    locIntegrableMulCompact f _ hfloc hCrossSmooth hCrossCompact hCrossSupport
  have hlocal :
      ∫ z in U, χ z * f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z in U,
          inner ℝ
            (if z.1 < 0 then
              χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (g z)) -
                f z • GKEK.gradP χ z
            else 0) (GKEK.gradP φ z) ∂volume +
        ∫ z in U,
          (if z.1 < 0 then
            -inner ℝ (A z (g z)) (GKEK.gradP χ z) +
              χ z * inner ℝ (B z) (g z) + χ z * S z +
                f z * GKEK.kineticTransport χ z
          else 0) * φ z ∂volume -
        ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m₀ := by
    have htime : ∀ z ∈ U, z.1 < 0 := hUt
    have hT1 := hTfirst
    have hT2 := hTsecond
    have hfluxA : IntegrableOn
        (fun z => inner ℝ (A z (g z)) (χ z • GKEK.gradP φ z)) U volume := hfluxFirst
    have hfluxB : IntegrableOn
        (fun z => inner ℝ (A z (g z)) (φ z • GKEK.gradP χ z)) U volume := hfluxSecond
    have hGradTerm : IntegrableOn
        (fun z => inner ℝ (g z) (χ z • GKEK.gradP φ z)) U volume :=
      locInnerMulCompact g (fun z => χ z • GKEK.gradP φ z) hgloc hVχφ
    have hCrossTerm := hCrossInt
    have hF1int : IntegrableOn
        (fun z => inner ℝ
          (if z.1 < 0 then
            χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (g z)) -
              f z • GKEK.gradP χ z else 0) (GKEK.gradP φ z)) U volume := by
      apply ((hfluxA.sub hGradTerm).sub hCrossTerm).congr
      apply (ae_restrict_iff' hU.measurableSet).2
      filter_upwards with z
      intro hzU
      have ht := htime z hzU
      simp [ht, sub_apply, inner_sub_left, inner_smul_left, inner_smul_right]
      ring
    have hAφ : IntegrableOn
        (fun z => inner ℝ (A z (g z)) (φ z • GKEK.gradP χ z)) U volume := hfluxB
    have hHφ : IntegrableOn
        (fun z => (inner ℝ (B z) (g z) + S z) * (χ z * φ z)) U volume := hdef.2.2.1
    have hTφχ : IntegrableOn
        (fun z => f z * (φ z * GKEK.kineticTransport χ z)) U volume := hT2
    have hF2int : IntegrableOn
        (fun z => (if z.1 < 0 then
          -inner ℝ (A z (g z)) (GKEK.gradP χ z) +
            χ z * inner ℝ (B z) (g z) + χ z * S z +
              f z * GKEK.kineticTransport χ z else 0) * φ z) U volume := by
      have hsum : IntegrableOn
          (fun z => -inner ℝ (A z (g z)) (φ z • GKEK.gradP χ z) +
            (inner ℝ (B z) (g z) + S z) * (χ z * φ z) +
            f z * (φ z * GKEK.kineticTransport χ z)) U volume :=
        ((hAφ.neg).add hHφ).add hTφχ
      apply hsum.congr
      apply (ae_restrict_iff' hU.measurableSet).2
      filter_upwards with z
      intro hzU
      have ht := htime z hzU
      simp [ht, inner_smul_right]
      ring
    have hGradScalarInt : IntegrableOn
        (fun z => χ z * inner ℝ (g z) (GKEK.gradP φ z)) U volume := by
      apply hGradTerm.congr
      filter_upwards with z
      simp [inner_smul_right]
    have hLapExpanded := hLap
    rw [integral_add hGradScalarInt hCrossTerm] at hLapExpanded
    have hleftSplit :
        ∫ z in U, χ z * f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
          -∫ z in U, f z * (χ z * GKEK.kineticTransport φ z) ∂volume +
            -∫ z in U, χ z * f z * GKEK.lapP φ z ∂volume := by
      calc
        _ = ∫ z in U,
            (-(f z * (χ z * GKEK.kineticTransport φ z)) +
              -(χ z * f z * GKEK.lapP φ z)) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          ring
        _ = _ := by
          simpa [integral_neg] using
            (integral_add (μ := volume.restrict U)
              (f := fun z => -(f z * (χ z * GKEK.kineticTransport φ z)))
              (g := fun z => -(χ z * f z * GKEK.lapP φ z))
              hT1.neg hLapInt.neg)
    rw [hleftSplit, hLapExpanded]
    have hEquationRearranged := hdefEq
    -- The remaining equality is finite-dimensional integral algebra after the pointwise flux expansions.
    have hfluxF1 :
        ∫ z in U,
          inner ℝ
            (if z.1 < 0 then
              χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (g z)) -
                f z • GKEK.gradP χ z
            else 0) (GKEK.gradP φ z) ∂volume =
          ∫ z in U, χ z * inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume -
            ∫ z in U, χ z * inner ℝ (g z) (GKEK.gradP φ z) ∂volume -
              ∫ z in U, f z * inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z) ∂volume := by
      have hAgScalar : IntegrableOn
          (fun z => χ z * inner ℝ (A z (g z)) (GKEK.gradP φ z)) U volume := by
        apply hfluxA.congr
        filter_upwards with z
        simp [inner_smul_right]
      have hF1point : ∀ᵐ z ∂volume.restrict U,
          inner ℝ
            (if z.1 < 0 then
              χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (g z)) -
                f z • GKEK.gradP χ z else 0) (GKEK.gradP φ z) =
          χ z * inner ℝ (A z (g z)) (GKEK.gradP φ z) -
            χ z * inner ℝ (g z) (GKEK.gradP φ z) -
              f z * inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z) := by
        apply (ae_restrict_iff' hU.measurableSet).2
        filter_upwards with z
        intro hzU
        have ht := htime z hzU
        simp [ht, sub_apply, inner_sub_left, inner_smul_left]
        ring
      calc
        _ = ∫ z in U,
            χ z * inner ℝ (A z (g z)) (GKEK.gradP φ z) -
              χ z * inner ℝ (g z) (GKEK.gradP φ z) -
                f z * inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z) ∂volume :=
          integral_congr_ae hF1point
        _ = _ := by
          calc
            _ = (∫ z in U,
                  χ z * inner ℝ (A z (g z)) (GKEK.gradP φ z) -
                    χ z * inner ℝ (g z) (GKEK.gradP φ z) ∂volume) -
                ∫ z in U, f z * inner ℝ (GKEK.gradP χ z) (GKEK.gradP φ z) ∂volume := by
              simpa using (integral_sub (μ := volume.restrict U)
                (hAgScalar.sub hGradScalarInt) hCrossTerm)
            _ = _ := by
              simpa using (integral_sub (μ := volume.restrict U)
                hAgScalar hGradScalarInt)
    have hfluxF2 :
        ∫ z in U,
          (if z.1 < 0 then
            -inner ℝ (A z (g z)) (GKEK.gradP χ z) +
              χ z * inner ℝ (B z) (g z) + χ z * S z +
                f z * GKEK.kineticTransport χ z
          else 0) * φ z ∂volume =
          -∫ z in U, φ z * inner ℝ (A z (g z)) (GKEK.gradP χ z) ∂volume +
            ∫ z in U, (inner ℝ (B z) (g z) + S z) * (χ z * φ z) ∂volume +
              ∫ z in U, f z * (φ z * GKEK.kineticTransport χ z) ∂volume := by
      have hAφscalar : IntegrableOn
          (fun z => φ z * inner ℝ (A z (g z)) (GKEK.gradP χ z)) U volume := by
        apply hAφ.congr
        filter_upwards with z
        simp [inner_smul_right]
      have hF2point : (fun z => (if z.1 < 0 then
        -inner ℝ (A z (g z)) (GKEK.gradP χ z) +
          χ z * inner ℝ (B z) (g z) + χ z * S z +
            f z * GKEK.kineticTransport χ z else 0) * φ z) =
        (fun z => -(φ z * inner ℝ (A z (g z)) (GKEK.gradP χ z)) +
          (inner ℝ (B z) (g z) + S z) * (χ z * φ z) +
            f z * (φ z * GKEK.kineticTransport χ z)) := by
        funext z
        by_cases ht : z.1 < 0
        · simp [ht]
          ring
        · have hφzero : φ z = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            intro hzφ
            exact ht ((hφsupport hzφ).2)
          simp [ht, hφzero]
      calc
        _ = ∫ z in U,
            -(φ z * inner ℝ (A z (g z)) (GKEK.gradP χ z)) +
              (inner ℝ (B z) (g z) + S z) * (χ z * φ z) +
                f z * (φ z * GKEK.kineticTransport χ z) ∂volume := by
          rw [hF2point]
        _ = (∫ z in U,
              -(φ z * inner ℝ (A z (g z)) (GKEK.gradP χ z)) +
                (inner ℝ (B z) (g z) + S z) * (χ z * φ z) ∂volume) +
              ∫ z in U, f z * (φ z * GKEK.kineticTransport χ z) ∂volume := by
          simpa using (integral_add (μ := volume.restrict U)
            ((hAφscalar.neg).add hHφ) hTφχ)
        _ = _ := by
          simpa [integral_neg] using (congrArg (fun x => x +
            ∫ z in U, f z * (φ z * GKEK.kineticTransport χ z) ∂volume)
            (integral_add (μ := volume.restrict U) hAφscalar.neg hHφ))
    rw [hfluxF1, hfluxF2]
    linarith [hEquationRearranged]
  -- On the open cylinder the zero extension agrees with χ f.
  have hleft :
      ∫ z in U, (if z.1 ≤ 0 then χ z * f z else 0) *
        (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
      ∫ z in U, χ z * f z *
        (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume := by
    apply integral_congr_ae
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards with z
    intro hzU
    have ht := hUt z hzU
    simp [ht.le]
  simpa [hleft] using hlocal

/-- The cutoff and derivative portion of the cutoff equation inside the backward time interval. -/
theorem localizationCutoff {d : ℕ} :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ R r : ℝ, (hR : 0 < R) → (hr : 0 < r) →
      r < R →
      let s : ℝ := (r + R) / 2
      ∃ χ : ℝ × GKEK.Phase d → ℝ,
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
        (∀ z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0), χ z = 1) ∧
        tsupport χ ⊆ {z : ℝ × GKEK.Phase d |
          -s ^ 2 < z.1 ∧ ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s} ∧
        (∀ z, ‖GKEK.gradP χ z‖ ≤ C₁ / (R - r)) ∧
        (∀ z, |GKEK.kineticTransport χ z| ≤
          C₁ * ((R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2)) := by
  refine ⟨10 * locCutoffSlope, mul_pos (by norm_num) locCutoffSlopeSpec.1, ?_⟩
  intro R r hR hr hrr
  let s : ℝ := (r + R) / 2
  obtain ⟨χ, hχsmooth, hχcompact, hχrange, hχone, hχsupport, hχeq⟩ :=
    locCutoffCandidateCore R r hR hr hrr
  refine ⟨χ, hχsmooth, hχcompact, hχrange, hχone, ?_, ?_, ?_⟩
  · simpa [s] using hχsupport
  · intro z
    have hgrad := locCutoffCandidatePGradientBound hR hr hrr z
    have hδ : 0 < R - r := sub_pos.mpr hrr
    have hscale : 4 * locCutoffSlope / (R - r) ≤
        10 * locCutoffSlope / (R - r) := by
      rw [div_le_div_iff₀ hδ hδ]
      nlinarith [locCutoffSlopeSpec.1]
    calc
      ‖GKEK.gradP χ z‖ ≤ 4 * locCutoffSlope / (R - r) := by
        simpa [hχeq] using hgrad
      _ ≤ (10 * locCutoffSlope) / (R - r) := hscale
  · intro z
    have htransport := locCutoffCandidateTransportBound hR hr hrr z
    simpa [hχeq, inv_pow] using htransport

/-- The full localized defect equation in the backward time interval, the cutoff equation inside the
backward time interval. -/
theorem localizationFormula {d : ℕ} (lam Λ : ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ R r : ℝ, (hR : 0 < R) → (hr : 0 < r) →
      r < R →
      let s : ℝ := (r + R) / 2
      let U : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)
      ∃ χ : ℝ × GKEK.Phase d → ℝ,
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
        (∀ z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0), χ z = 1) ∧
        tsupport χ ⊆ {z : ℝ × GKEK.Phase d |
          -s ^ 2 < z.1 ∧ ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s} ∧
        (∀ z, ‖GKEK.gradP χ z‖ ≤ C₁ / (R - r)) ∧
        (∀ z, |GKEK.kineticTransport χ z| ≤
          C₁ * ((R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2)) ∧
        ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
          (B : ℝ × GKEK.Phase d → GKEK.Pos d)
          (S f : ℝ × GKEK.Phase d → ℝ),
          (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) →
          (hfH : GKEK.IsKineticCylinderH R hR
            (0, GKEK.Phase.mk 0 0) f) →
          (hf : GKEK.IsWeakSubsolution U A B S f) →
          (hfNonneg : ∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
          ∃ g : ℝ × GKEK.Phase d → GKEK.Pos d,
          ∃ m : Measure {z : ℝ × GKEK.Phase d // z ∈ U},
            GKEK.WeakSubsolutionWithGradient U A B S f g ∧
            Measure.Regular m ∧ IsFiniteMeasureOnCompacts m ∧
            (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
              -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
                -∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume +
                  ∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume -
                    ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m) ∧
            let m₀ : Measure {z : ℝ × GKEK.Phase d // z ∈ U} :=
              Measure.withDensity m (fun z => ENNReal.ofReal (χ z.1))
            Measure.Regular m₀ ∧ IsFiniteMeasureOnCompacts m₀ ∧
            let F₁χ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
              if z.1 < 0 then
                χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (g z)) -
                  f z • GKEK.gradP χ z
              else 0
            let F₂χ : ℝ × GKEK.Phase d → ℝ := fun z =>
              if z.1 < 0 then
                -inner ℝ (A z (g z)) (GKEK.gradP χ z) +
                  χ z * inner ℝ (B z) (g z) + χ z * S z +
                    f z * GKEK.kineticTransport χ z
              else 0
            tsupport F₁χ ⊆ tsupport χ ∩ {z | z.1 ≤ 0} ∧
            tsupport F₂χ ⊆ tsupport χ ∩ {z | z.1 ≤ 0} ∧
            let fχ : ℝ × GKEK.Phase d → ℝ := fun z =>
              if z.1 ≤ 0 then χ z * f z else 0
            ∃ K : Set (ℝ × GKEK.Phase d), IsCompact K ∧
              K ⊆ {z : ℝ × GKEK.Phase d |
                -s ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s} ∧
              tsupport fχ ⊆ K ∧ tsupport F₁χ ⊆ K ∧ tsupport F₂χ ⊆ K ∧
              (Measure.map Subtype.val m₀).support ⊆ K ∧
              (∀ φ : ℝ × GKEK.Phase d → ℝ,
                GKEK.IsSmoothCompactTimePhaseTest φ →
                tsupport φ ⊆ (U ∩ {z | z.1 < 0}) →
                ∫ z, fχ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
                  -∫ z, inner ℝ (F₁χ z) (GKEK.gradP φ z) ∂volume +
                    ∫ z, F₂χ z * φ z ∂volume -
                      ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m₀) := by
  obtain ⟨C₁, hC₁, hcut⟩ := localizationCutoff (d := d)
  refine ⟨C₁, hC₁, ?_⟩
  intro R r hR hr hrr
  let s : ℝ := (r + R) / 2
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)
  obtain ⟨χ, hχsmooth, hχcompact, hχrange, hχone, hχsupport,
    hχgrad, hχtransport⟩ := hcut R r hR hr hrr
  have hχsupport' : tsupport χ ⊆
      {z : ℝ × GKEK.Phase d | -s ^ 2 < z.1 ∧
        ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s} := by
    simpa [s] using hχsupport
  refine ⟨χ, hχsmooth, hχcompact, hχrange, hχone, hχsupport', hχgrad,
    hχtransport, ?_⟩
  intro A B S f hcoef hfH hf hfNonneg
  have hU : IsOpen U := locOpenCenteredCylinder R hR
  have hUt : ∀ z ∈ U, z.1 < 0 := by
    intro z hz
    rcases hz with ⟨_, hztime, _, _⟩
    exact hztime
  rcases hfH with ⟨gH, hfmem, hgmem, hweakH⟩
  have hfSpace : f ∈ GKEK.HSpace U := ⟨gH, hweakH⟩
  obtain ⟨g, m, hweak, hmregular, hmfinite, hEquation⟩ :=
    locDefectWitness U hU lam Λ A B S f hcoef hfSpace hf
  have hEquationTarget : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      tsupport φ ⊆ U →
      -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume +
          ∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume -
            ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m := by
    intro φ hφ hφU
    exact (hEquation φ hφ hφU).2.2.2.2
  let m₀ : Measure {z : ℝ × GKEK.Phase d // z ∈ U} :=
    Measure.withDensity m (fun z => ENNReal.ofReal (χ z.1))
  have hm₀regular : Measure.Regular m₀ := by
    dsimp [m₀]
    exact locWeightedDefectRegular hU m hmfinite χ hχrange
  have hm₀le : m₀ ≤ m := by
    dsimp [m₀]
    calc
      m.withDensity (fun z => ENNReal.ofReal (χ z.1)) ≤ m.withDensity 1 :=
        withDensity_mono (ae_of_all _ fun z => by
          simpa using ENNReal.ofReal_le_ofReal (hχrange z.1).2)
      _ = m := withDensity_one
  have hm₀finite : IsFiniteMeasureOnCompacts m₀ := by
    refine ⟨fun K hK => ?_⟩
    exact (hm₀le K).trans_lt (hmfinite.lt_top_of_isCompact hK)
  let F₁χ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if z.1 < 0 then
      χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (g z)) -
        f z • GKEK.gradP χ z
    else 0
  let F₂χ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z.1 < 0 then
      -inner ℝ (A z (g z)) (GKEK.gradP χ z) +
        χ z * inner ℝ (B z) (g z) + χ z * S z +
          f z * GKEK.kineticTransport χ z
    else 0
  have hF₁χzero : ∀ z, z ∉ tsupport χ → F₁χ z = 0 := by
    intro z hz
    have hχz := image_eq_zero_of_notMem_tsupport hz
    have hderiv := locDerivativesZeroOutsideSupport χ hχsmooth z hz
    simp [F₁χ, hχz, hderiv.1]
  have hF₁χtime : ∀ z, 0 < z.1 → F₁χ z = 0 := by
    intro z hz
    simp [F₁χ, not_lt_of_ge (le_of_lt hz)]
  have hF₁χsupport : tsupport F₁χ ⊆
      tsupport χ ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ 0} :=
    locPreterminalSupportSubset χ F₁χ hF₁χzero hF₁χtime
  have hF₂χzero : ∀ z, z ∉ tsupport χ → F₂χ z = 0 := by
    intro z hz
    have hχz := image_eq_zero_of_notMem_tsupport hz
    have hderiv := locDerivativesZeroOutsideSupport χ hχsmooth z hz
    have hTχz : GKEK.kineticTransport χ z = 0 := by
      simp [GKEK.kineticTransport, hderiv.2.1, hderiv.2.2]
    simp [F₂χ, hχz, hderiv.1, hTχz]
  have hF₂χtime : ∀ z, 0 < z.1 → F₂χ z = 0 := by
    intro z hz
    simp [F₂χ, not_lt_of_ge (le_of_lt hz)]
  have hF₂χsupport : tsupport F₂χ ⊆
      tsupport χ ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ 0} :=
    locPreterminalSupportSubset χ F₂χ hF₂χzero hF₂χtime
  let fχ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z.1 ≤ 0 then χ z * f z else 0
  have hfχzero : ∀ z, z ∉ tsupport χ → fχ z = 0 := by
    intro z hz
    simp [fχ, image_eq_zero_of_notMem_tsupport hz]
  have hfχtime : ∀ z, 0 < z.1 → fχ z = 0 := by
    intro z hz
    simp [fχ, not_le_of_gt hz]
  have hfχsupport : tsupport fχ ⊆
      tsupport χ ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ 0} :=
    locPreterminalSupportSubset χ fχ hfχzero hfχtime
  let K : Set (ℝ × GKEK.Phase d) :=
    tsupport χ ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ 0}
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact locCutoffPastCompact χ hχcompact
  have hKmargin : K ⊆ {z : ℝ × GKEK.Phase d |
      -s ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s} := by
    rintro z ⟨hzχ, hzt⟩
    have hzmargin := hχsupport' hzχ
    exact ⟨hzmargin.1, hzt, hzmargin.2.1, hzmargin.2.2⟩
  have hfχK : tsupport fχ ⊆ K := by simpa [K] using hfχsupport
  have hF₁χK : tsupport F₁χ ⊆ K := by simpa [K] using hF₁χsupport
  have hF₂χK : tsupport F₂χ ⊆ K := by simpa [K] using hF₂χsupport
  have hm₀support : (Measure.map Subtype.val m₀).support ⊆ K := by
    simpa [K, m₀] using locAmbientWeightedSupportSubset χ hUt m
  refine ⟨g, m, hweak, hmregular, hmfinite, hEquationTarget, ?_⟩
  refine ⟨hm₀regular, hm₀finite, ?_⟩
  refine ⟨hF₁χsupport, hF₂χsupport, ?_⟩
  refine ⟨K, hKcompact, hKmargin, hfχK, hF₁χK, hF₂χK, hm₀support, ?_⟩
  intro φ hφ hφsupport
  have hLocal := locLocalizedEquation f A B S g m χ lam Λ hcoef hweak
    hEquation hχsmooth hχcompact (fun z => (hχrange z).1) hU hUt m₀ rfl
  have hTsupport : tsupport (GKEK.kineticTransport φ) ⊆ tsupport φ :=
    locTransportSupportSubset φ hφ.1
  have hLsupport : tsupport (GKEK.lapP φ) ⊆ tsupport φ :=
    locLapPSupportSubset φ hφ.1
  have hGradSupport : tsupport (GKEK.gradP φ) ⊆ tsupport φ :=
    locGradPSupportSubset φ hφ.1
  have hLeftWhole :
      ∫ z, fχ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        ∫ z in U, fχ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
    intro z hzU
    have hφnot : z ∉ tsupport φ := by
      intro hφz
      exact hzU ((hφsupport hφz).1)
    have hTzero : GKEK.kineticTransport φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hTz => hφnot (hTsupport hTz))
    have hLzero : GKEK.lapP φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hLz => hφnot (hLsupport hLz))
    simp [hTzero, hLzero]
  have hF₁Whole :
      ∫ z, inner ℝ (F₁χ z) (GKEK.gradP φ z) ∂volume =
        ∫ z in U, inner ℝ (F₁χ z) (GKEK.gradP φ z) ∂volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
    intro z hzU
    have hφnot : z ∉ tsupport φ := by
      intro hφz
      exact hzU ((hφsupport hφz).1)
    have hgradzero : GKEK.gradP φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hGz => hφnot (hGradSupport hGz))
    simp [hgradzero]
  have hF₂Whole :
      ∫ z, F₂χ z * φ z ∂volume = ∫ z in U, F₂χ z * φ z ∂volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
    intro z hzU
    have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport (by
      intro hφz
      exact hzU ((hφsupport hφz).1))
    simp [hφz]
  rw [hLeftWhole, hF₁Whole, hF₂Whole]
  have hLeftU :
      ∫ z in U, fχ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        ∫ z in U, χ z * f z *
          (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    simp [fχ, (hUt z hz).le, mul_assoc]
  have hF₁U :
      ∫ z in U, inner ℝ (F₁χ z) (GKEK.gradP φ z) ∂volume =
        ∫ z in U,
          inner ℝ
            (if z.1 < 0 then
              χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (g z)) -
                f z • GKEK.gradP χ z
            else 0) (GKEK.gradP φ z) ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    simp [F₁χ]
  have hF₂U :
      ∫ z in U, F₂χ z * φ z ∂volume =
        ∫ z in U,
          (if z.1 < 0 then
            -inner ℝ (A z (g z)) (GKEK.gradP χ z) +
              χ z * inner ℝ (B z) (g z) + χ z * S z +
                f z * GKEK.kineticTransport χ z
          else 0) * φ z ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    rfl
  rw [hLeftU, hF₁U, hF₂U]
  exact hLocal φ hφ hφsupport

end GKEK.Internal.Regularity

end
