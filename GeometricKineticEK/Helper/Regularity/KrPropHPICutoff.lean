/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Cutoff estimate for the kinetic Poincaré inequality
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace GKEK.Internal.Regularity

private noncomputable def hpiRadialCutoff {d : ℕ} (ε : ℝ) (x : GKEK.Pos d) : ℝ :=
  Real.smoothTransition ((1 - ‖x‖) / ε)

private lemma hpiRadialCutoff_contDiff {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ContDiff ℝ ∞ (hpiRadialCutoff ε : GKEK.Pos d → ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hrad : 0 < 1 - ε := by linarith
    have hev : hpiRadialCutoff ε =ᶠ[𝓝 (0 : GKEK.Pos d)] (fun _ => (1 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : GKEK.Pos d) hrad] with y hy
      rw [hpiRadialCutoff, Real.smoothTransition.one_of_one_le]
      apply (one_le_div hε).2
      rw [mem_ball_zero_iff] at hy
      linarith
    exact (contDiffAt_const).congr_of_eventuallyEq hev
  · have hnorm : ContDiffAt ℝ ∞ (fun y : GKEK.Pos d => ‖y‖) x :=
      contDiffAt_norm ℝ hx
    have harg : ContDiffAt ℝ ∞ (fun y : GKEK.Pos d => (1 - ‖y‖) / ε) x := by
      exact (contDiffAt_const.sub hnorm).div_const _
    exact Real.smoothTransition.contDiff.contDiffAt.comp x harg

private lemma hpiRadialCutoff_nonneg {d : ℕ} {ε : ℝ} (x : GKEK.Pos d) :
    0 ≤ hpiRadialCutoff ε x := by
  exact Real.smoothTransition.nonneg _

private lemma hpiRadialCutoff_le_one {d : ℕ} {ε : ℝ} (x : GKEK.Pos d) :
    hpiRadialCutoff ε x ≤ 1 := by
  exact Real.smoothTransition.le_one _

private lemma hpiRadialCutoff_eq_one {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : GKEK.Pos d} (hx : ‖x‖ ≤ 1 - ε) : hpiRadialCutoff ε x = 1 := by
  rw [hpiRadialCutoff, Real.smoothTransition.one_of_one_le]
  apply (one_le_div hε).2
  linarith

private lemma hpiRadialCutoff_eq_zero_of_one_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : GKEK.Pos d} (hx : 1 ≤ ‖x‖) : hpiRadialCutoff ε x = 0 := by
  rw [hpiRadialCutoff, Real.smoothTransition.zero_of_nonpos]
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · exact le_of_lt hε

private noncomputable def hpiPhaseCutoff {d : ℕ} (ε : ℝ) (y : GKEK.Phase d) : ℝ :=
  hpiRadialCutoff ε y.q * hpiRadialCutoff ε y.p

private lemma hpiPhaseCutoff_contDiff {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ContDiff ℝ ∞ (hpiPhaseCutoff ε : GKEK.Phase d → ℝ) := by
  have hqproj : ContDiff ℝ ∞ (GKEK.Phase.q (d := d)) := by
    change ContDiff ℝ ∞ (fun y : GKEK.Phase d => WithLp.fst y)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hpproj : ContDiff ℝ ∞ (GKEK.Phase.p (d := d)) := by
    change ContDiff ℝ ∞ (fun y : GKEK.Phase d => WithLp.snd y)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hq := (hpiRadialCutoff_contDiff hε hε1).comp hqproj
  have hp := (hpiRadialCutoff_contDiff hε hε1).comp hpproj
  change ContDiff ℝ ∞ (fun y : GKEK.Phase d =>
    hpiRadialCutoff ε y.q * hpiRadialCutoff ε y.p)
  exact hq.mul hp

private lemma hpiPhaseCutoff_nonneg {d : ℕ} {ε : ℝ} (y : GKEK.Phase d) :
    0 ≤ hpiPhaseCutoff ε y := by
  exact mul_nonneg (hpiRadialCutoff_nonneg _) (hpiRadialCutoff_nonneg _)

private lemma hpiPhaseCutoff_le_one {d : ℕ} {ε : ℝ} (y : GKEK.Phase d) :
    hpiPhaseCutoff ε y ≤ 1 := by
  have hb0 : 0 ≤ hpiRadialCutoff ε y.p := hpiRadialCutoff_nonneg _
  calc
    hpiRadialCutoff ε y.q * hpiRadialCutoff ε y.p ≤
        1 * hpiRadialCutoff ε y.p := by
      exact mul_le_mul_of_nonneg_right (hpiRadialCutoff_le_one _) hb0
    _ = hpiRadialCutoff ε y.p := one_mul _
    _ ≤ 1 := hpiRadialCutoff_le_one _

private lemma hpiPhaseCutoff_eq_one {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {y : GKEK.Phase d} (hq : ‖y.q‖ ≤ 1 - ε) (hp : ‖y.p‖ ≤ 1 - ε) :
    hpiPhaseCutoff ε y = 1 := by
  simp [hpiPhaseCutoff, hpiRadialCutoff_eq_one hε hq,
    hpiRadialCutoff_eq_one hε hp]

private lemma hpiPhaseCutoff_support_subset {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Function.support (hpiPhaseCutoff ε) ⊆
      {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1} := by
  intro y hy
  simp only [Function.mem_support, ne_eq, hpiPhaseCutoff] at hy
  have hq : hpiRadialCutoff ε y.q ≠ 0 := by
    intro hz
    apply hy
    simp [hz]
  have hp : hpiRadialCutoff ε y.p ≠ 0 := by
    intro hz
    apply hy
    simp [hz]
  constructor
  · by_contra h
    have hz := hpiRadialCutoff_eq_zero_of_one_le hε (le_of_not_gt h)
    exact hq hz
  · by_contra h
    have hz := hpiRadialCutoff_eq_zero_of_one_le hε (le_of_not_gt h)
    exact hp hz

private lemma hpiPhaseCutoff_hasCompactSupport {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (hpiPhaseCutoff (d := d) ε) := by
  rw [hasCompactSupport_def]
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : GKEK.Phase d) 2)
    isClosed_closure ?_
  apply closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  have hys := hpiPhaseCutoff_support_subset hε hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖y‖ ^ 2 = ‖y.q‖ ^ 2 + ‖y.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 y
  have hq : ‖y.q‖ < 1 := hys.1
  have hp : ‖y.p‖ < 1 := hys.2
  have hqSq : ‖y.q‖ ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1 + ‖y.q‖ by positivity)]
  have hpSq : ‖y.p‖ ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < 1 + ‖y.p‖ by positivity)]
  have hyNorm : ‖y‖ < 2 := by nlinarith [sq_nonneg (‖y‖ - 2)]
  exact hyNorm.le

private lemma hpiSmoothTransitionDerivativeBound :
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
    have hzero : deriv Real.smoothTransition x = 0 := by
      simpa using hd.deriv
    simp [hzero]
  · by_cases hright : 1 < x
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => (1 : ℝ)) := by
        filter_upwards [eventually_gt_nhds hright] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      have hd := (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
      have hzero : deriv Real.smoothTransition x = 0 := by
        simpa using hd.deriv
      simp [hzero]
    · have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
      exact (hM₀ x hx).trans (le_max_left _ _)

private lemma hpiSmoothTransitionLipschitz :
    ∃ M : ℝ, 0 < M ∧ LipschitzWith (Real.toNNReal M) Real.smoothTransition := by
  obtain ⟨M, hM, hbound⟩ := hpiSmoothTransitionDerivativeBound
  have hfd : ∀ x : ℝ, ‖fderiv ℝ Real.smoothTransition x‖₊ ≤ Real.toNNReal M := by
    intro x
    have hreal : ‖fderiv ℝ Real.smoothTransition x‖ ≤ M := by
      simpa [norm_deriv_eq_norm_fderiv] using hbound x
    apply NNReal.coe_le_coe.mp
    rw [Real.toNNReal_of_nonneg hM.le]
    exact hreal
  have hTC : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := by
    simpa using (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))
  have hTdiff : Differentiable ℝ Real.smoothTransition := hTC.differentiable (by simp)
  exact ⟨M, hM, lipschitzWith_of_nnNorm_fderiv_le
    hTdiff hfd⟩

private lemma hpiRadialCutoff_lipschitz {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) (hT : LipschitzWith (Real.toNNReal M) Real.smoothTransition) :
    LipschitzWith (Real.toNNReal M * Real.toNNReal ε⁻¹)
      (hpiRadialCutoff (d := d) ε) := by
  have harg : LipschitzWith (Real.toNNReal ε⁻¹) (fun x : ℝ => (1 - x) / ε) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have he : (Real.toNNReal ε⁻¹ : ℝ) = ε⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr hε.le)
    rw [Real.dist_eq, Real.dist_eq, he]
    have hdiff : (1 - x) / ε - (1 - y) / ε = (y - x) * ε⁻¹ := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hε.le), abs_sub_comm y x]
    exact le_of_eq (by ring)
  have hnorm : LipschitzWith 1 (fun x : GKEK.Pos d => ‖x‖) := lipschitzWith_one_norm
  have hcomp : LipschitzWith (Real.toNNReal M * Real.toNNReal ε⁻¹)
      (Real.smoothTransition ∘ (fun x : ℝ => (1 - x) / ε) ∘ fun x : GKEK.Pos d => ‖x‖) := by
    simpa [mul_one] using hT.comp (harg.comp hnorm)
  change LipschitzWith (Real.toNNReal M * Real.toNNReal ε⁻¹)
    (fun x : GKEK.Pos d => Real.smoothTransition ((1 - ‖x‖) / ε))
  exact hcomp

private lemma hpiPhaseQLipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.q (d := d)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  change dist (WithLp.fst y) (WithLp.fst z) ≤ 1 * dist y z
  rw [dist_eq_norm]
  calc
    ‖WithLp.fst y - WithLp.fst z‖ = ‖WithLp.fst (y - z)‖ := by
      rw [WithLp.sub_fst]
    _ ≤ ‖y - z‖ := WithLp.norm_fst_le (p := 2) (α := GKEK.Pos d)
      (β := GKEK.Pos d) (y - z)
    _ = 1 * ‖y - z‖ := by simp

private lemma hpiPhasePLipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.p (d := d)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  change dist (WithLp.snd y) (WithLp.snd z) ≤ 1 * dist y z
  rw [dist_eq_norm]
  calc
    ‖WithLp.snd y - WithLp.snd z‖ = ‖WithLp.snd (y - z)‖ := by
      rw [WithLp.sub_snd]
    _ ≤ ‖y - z‖ := WithLp.norm_snd_le (p := 2) (α := GKEK.Pos d)
      (β := GKEK.Pos d) (y - z)
    _ = 1 * ‖y - z‖ := by simp

private lemma hpiPhaseCutoff_lipschitz {d : ℕ} {ε M : ℝ} (hε : 0 < ε)
    (hM : LipschitzWith (Real.toNNReal M) Real.smoothTransition) :
    LipschitzWith
      ((Real.toNNReal M * Real.toNNReal ε⁻¹) + (Real.toNNReal M * Real.toNNReal ε⁻¹))
      (hpiPhaseCutoff (d := d) ε) := by
  have hrad := hpiRadialCutoff_lipschitz (d := d) hε M hM
  have hq : LipschitzWith (Real.toNNReal M * Real.toNNReal ε⁻¹)
      (fun y : GKEK.Phase d => hpiRadialCutoff ε y.q) := by
    change LipschitzWith (Real.toNNReal M * Real.toNNReal ε⁻¹)
      (hpiRadialCutoff ε ∘ GKEK.Phase.q)
    simpa [mul_one] using hrad.comp hpiPhaseQLipschitz
  have hp : LipschitzWith (Real.toNNReal M * Real.toNNReal ε⁻¹)
      (fun y : GKEK.Phase d => hpiRadialCutoff ε y.p) := by
    change LipschitzWith (Real.toNNReal M * Real.toNNReal ε⁻¹)
      (hpiRadialCutoff ε ∘ GKEK.Phase.p)
    simpa [mul_one] using hrad.comp hpiPhasePLipschitz
  change LipschitzWith
    ((Real.toNNReal M * Real.toNNReal ε⁻¹) + (Real.toNNReal M * Real.toNNReal ε⁻¹))
    (fun y : GKEK.Phase d =>
    hpiRadialCutoff ε y.q * hpiRadialCutoff ε y.p)
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  let fq : GKEK.Phase d → ℝ := fun w => hpiRadialCutoff ε w.q
  let fp : GKEK.Phase d → ℝ := fun w => hpiRadialCutoff ε w.p
  let K : ℝ := ↑(Real.toNNReal M * Real.toNNReal ε⁻¹)
  have hqabs : |fq y - fq z| ≤ K * dist y z := by
    have h := (lipschitzWith_iff_dist_le_mul.mp hq) y z
    simpa [fq, K, Real.dist_eq] using h
  have hpabs : |fp y - fp z| ≤ K * dist y z := by
    have h := (lipschitzWith_iff_dist_le_mul.mp hp) y z
    simpa [fp, K, Real.dist_eq] using h
  have hfp : |fp y| ≤ 1 := by
    rw [abs_of_nonneg (hpiRadialCutoff_nonneg _)]
    exact hpiRadialCutoff_le_one _
  have hfq : |fq z| ≤ 1 := by
    rw [abs_of_nonneg (hpiRadialCutoff_nonneg _)]
    exact hpiRadialCutoff_le_one _
  calc
    dist (fq y * fp y) (fq z * fp z) =
        |(fq y - fq z) * fp y + fq z * (fp y - fp z)| := by
      rw [Real.dist_eq]
      congr 1
      ring
    _ ≤ |fq y - fq z| * |fp y| + |fq z| * |fp y - fp z| := by
      simpa only [abs_mul] using
        (abs_add_le ((fq y - fq z) * fp y) (fq z * (fp y - fp z)))
    _ ≤ K * dist y z + K * dist y z := add_le_add
      (calc
        |fq y - fq z| * |fp y| ≤ |fq y - fq z| * 1 :=
          mul_le_mul_of_nonneg_left hfp (abs_nonneg _)
        _ = |fq y - fq z| := mul_one _
        _ ≤ K * dist y z := hqabs)
      (calc
        |fq z| * |fp y - fp z| ≤ 1 * |fp y - fp z| :=
          mul_le_mul_of_nonneg_right hfq (abs_nonneg _)
        _ = |fp y - fp z| := one_mul _
        _ ≤ K * dist y z := hpabs)
    _ = ↑((Real.toNNReal M * Real.toNNReal ε⁻¹) +
        (Real.toNNReal M * Real.toNNReal ε⁻¹)) * dist y z := by
      rw [NNReal.coe_add]
      dsimp [K]
      ring

private def hpiQminus {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (d := d) 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)

private def hpiQone {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)

private def hpiQ5 {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (d := d) 5 (by norm_num) (0, GKEK.Phase.mk 0 0)

private lemma hpiKineticCylinder_measurableSet {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private lemma hpiQminus_subset_Q5 {d : ℕ} : hpiQminus (d := d) ⊆ hpiQ5 := by
  intro z hz
  simp only [hpiQminus, GKEK.kineticCylinder, one_pow, GKEK.Phase.q,
    WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero, sub_neg_eq_add, GKEK.Phase.p,
    smul_zero, WithLp.ofLp_snd, mem_ofPred_eq, hpiQ5, zero_sub] at hz ⊢
  rcases hz with ⟨ht₀, ht₁, hx, hv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · exact lt_trans hx (by norm_num)
  · exact lt_trans hv (by norm_num)

private lemma hpiQone_subset_Q5 {d : ℕ} : hpiQone (d := d) ⊆ hpiQ5 := by
  intro z hz
  simp only [hpiQone, GKEK.kineticCylinder, one_pow, zero_sub, GKEK.Phase.q,
    WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero, GKEK.Phase.p, smul_zero,
    WithLp.ofLp_snd, mem_ofPred_eq, hpiQ5] at hz ⊢
  rcases hz with ⟨ht₀, ht₁, hx, hv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · exact lt_trans hx (by norm_num)
  · exact lt_trans hv (by norm_num)

private lemma hpiQminus_finite {d : ℕ} :
    volume (hpiQminus (d := d)) < (⊤ : ENNReal) := by
  have hsub : hpiQminus (d := d) ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 4 := by
    intro z hz
    simp only [hpiQminus, GKEK.kineticCylinder] at hz
    rcases hz with ⟨ht₀, ht₁, hx, hv⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le_iff.mpr
    constructor
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    · have hphase : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
      have hq : ‖z.2.q‖ < 1 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hx
      have hp : ‖z.2.p‖ < 1 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hv
      have hq2 : ‖z.2.q‖ ^ 2 < 1 := by
        nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1 + ‖z.2.q‖ by positivity)]
      have hp2 : ‖z.2.p‖ ^ 2 < 1 := by
        nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < 1 + ‖z.2.p‖ by positivity)]
      have hphase' : ‖z.2‖ < 2 := by
        nlinarith [hphase, hq2, hp2, sq_nonneg (‖z.2‖ - 2)]
      exact hphase'.le.trans (by norm_num)
  exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 4).measure_lt_top

private lemma hpiQminus_pos {d : ℕ} : 0 < volume (hpiQminus (d := d)) := by
  let c : ℝ × GKEK.Phase d := (-5 / 2, GKEK.Phase.mk 0 0)
  have hball : Metric.ball c (1 / 4 : ℝ) ⊆ hpiQminus (d := d) := by
    intro z hz
    have hz' : max ‖(z - c).1‖ ‖(z - c).2‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hz
    have ht₀ : |z.1 - c.1| < 1 / 4 := by
      simpa [Real.norm_eq_abs] using (le_max_left _ _).trans_lt hz'
    have ht : |z.1 + 5 / 2| < 1 / 4 := by
      calc
        |z.1 + 5 / 2| = |z.1 - c.1| := by congr 1; dsimp [c]; ring
        _ < 1 / 4 := ht₀
    have hv₀ : ‖z.2 - c.2‖ < 1 / 4 := (le_max_right _ _).trans_lt hz'
    have hc₂ : c.2 = 0 := by
      apply WithLp.ofLp_injective 2
      simp [c, GKEK.Phase.mk]
    have hv : ‖z.2‖ < 1 / 4 := by simpa [hc₂] using hv₀
    simp [hpiQminus, GKEK.kineticCylinder, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have htl := (abs_lt.mp ht).1
      nlinarith
    · have htu := (abs_lt.mp ht).2
      nlinarith
    · have hq := WithLp.norm_fst_le (p := 2) (α := GKEK.Pos d)
        (β := GKEK.Pos d) z.2
      exact (lt_of_le_of_lt hq hv).trans (by norm_num)
    · have hp := WithLp.norm_snd_le (p := 2) (α := GKEK.Pos d)
        (β := GKEK.Pos d) z.2
      exact (lt_of_le_of_lt hp hv).trans (by norm_num)
  exact Metric.measure_ball_pos volume c (by norm_num) |>.trans_le (measure_mono hball)

private lemma hpiSmallerCylinder_subset {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    GKEK.kineticCylinder (d := d) (1 - ε) (by linarith) (-2, GKEK.Phase.mk 0 0) ⊆
      hpiQminus := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.mk,
    sub_zero, sub_neg_eq_add, GKEK.Phase.p, smul_zero, WithLp.ofLp_snd,
    mem_ofPred_eq, hpiQminus, one_pow] at hz ⊢
  rcases hz with ⟨ht₀, ht₁, hx, hv⟩
  have hr₀ : 0 ≤ 1 - ε := by linarith
  have hr₁ : 1 - ε ≤ 1 := by linarith
  have hr₂ : (1 - ε) ^ 2 ≤ 1 := by
    calc
      (1 - ε) ^ 2 ≤ 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  have hr₃ : (1 - ε) ^ 3 ≤ 1 := by
    calc
      (1 - ε) ^ 3 ≤ 1 ^ 3 := by gcongr
      _ = 1 := by norm_num
  refine ⟨?_, ht₁, ?_, ?_⟩
  · nlinarith
  · exact lt_of_lt_of_le hx hr₃
  · exact lt_of_lt_of_le hv hr₁

private lemma hpiSmallPhaseCutoff_eq_one {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1)
    {z : ℝ × GKEK.Phase d}
    (hz : z ∈ GKEK.kineticCylinder (d := d) (1 - ε) (by linarith)
      (-2, GKEK.Phase.mk 0 0)) :
    hpiPhaseCutoff ε z.2 = 1 := by
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.mk,
    sub_zero, sub_neg_eq_add, GKEK.Phase.p, smul_zero, WithLp.ofLp_snd,
    mem_ofPred_eq] at hz
  rcases hz with ⟨_, _, hx, hv⟩
  have hr : 0 ≤ 1 - ε := by linarith
  have hr₁ : 1 - ε ≤ 1 := by linarith
  have hr₂ : (1 - ε) ^ 2 ≤ 1 := by
    calc
      (1 - ε) ^ 2 ≤ 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  have hcube : (1 - ε) ^ 3 ≤ 1 - ε := by
    calc
      (1 - ε) ^ 3 = (1 - ε) ^ 2 * (1 - ε) := by ring
      _ ≤ 1 * (1 - ε) := mul_le_mul_of_nonneg_right hr₂ hr
      _ = 1 - ε := by ring
  have hq : ‖z.2.q‖ ≤ 1 - ε := by
    exact (le_of_lt hx).trans hcube
  have hp : ‖z.2.p‖ ≤ 1 - ε := by
    exact le_of_lt hv
  exact hpiPhaseCutoff_eq_one hε hq hp

private lemma hpiBernoulli {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    1 - (1 - x) ^ n ≤ (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
      have ha₀ : 0 ≤ 1 - x := by linarith
      have ha₁ : 1 - x ≤ 1 := by linarith
      have hp₀ : 0 ≤ (1 - x) ^ n := pow_nonneg ha₀ _
      have hp₁ : (1 - x) ^ n ≤ 1 := pow_le_one₀ ha₀ ha₁
      rw [pow_succ]
      calc
        1 - (1 - x) ^ n * (1 - x) =
            1 - (1 - x) ^ n + (1 - x) ^ n * x := by ring
        _ ≤ (n : ℝ) * x + x := add_le_add ih (by
          simpa using mul_le_mul_of_nonneg_right hp₁ hx₀)
        _ = ((n + 1 : ℕ) : ℝ) * x := by push_cast; ring

private lemma hpiCutoffDeficit_bound {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (ϕ : GKEK.Phase d → ℝ)
    (hϕcont : Continuous ϕ) (hϕnonneg : ∀ y, 0 ≤ ϕ y)
    (hϕle : ∀ y, ϕ y ≤ 1)
    (hϕsmall : ∀ z ∈ GKEK.kineticCylinder (d := d) (1 - ε) (by linarith)
      (-2, GKEK.Phase.mk 0 0), ϕ z.2 = 1) :
    (∫ z' in hpiQminus (d := d), 1 - ϕ z'.2 ∂volume) /
      (volume (hpiQminus (d := d))).toReal ≤ (4 * (d : ℝ) + 2) * ε := by
  let Qm := hpiQminus (d := d)
  let Qs := GKEK.kineticCylinder (d := d) (1 - ε) (by linarith)
    (-2, GKEK.Phase.mk 0 0)
  let unit := GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let N : ℕ := 4 * d + 2
  have hQmfin : volume Qm < (⊤ : ENNReal) := hpiQminus_finite
  have hQmpos : 0 < volume Qm := hpiQminus_pos
  have hQmreal : 0 < (volume Qm).toReal := ENNReal.toReal_pos hQmpos.ne' hQmfin.ne
  have hQmMeas : MeasurableSet Qm := by
    dsimp [Qm, hpiQminus]
    exact hpiKineticCylinder_measurableSet 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)
  have hQsMeas : MeasurableSet Qs := by
    dsimp [Qs]
    exact hpiKineticCylinder_measurableSet (1 - ε) (by linarith) _
  have hϕInt : IntegrableOn (fun z' : ℝ × GKEK.Phase d => ϕ z'.2) Qm volume := by
    refine IntegrableOn.of_bound hQmfin
      ((hϕcont.comp continuous_snd).aestronglyMeasurable.restrict) 1 ?_
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hϕnonneg z.2)]
    exact hϕle z.2
  have hϕIntSmall : IntegrableOn (fun z' : ℝ × GKEK.Phase d => ϕ z'.2) Qs volume :=
    hϕInt.mono_set (hpiSmallerCylinder_subset hε hε1)
  have hϕEqSmall :
      ∫ z' in Qs, ϕ z'.2 ∂volume = (volume Qs).toReal := by
    calc
      ∫ z' in Qs, ϕ z'.2 ∂volume = ∫ z' in Qs, (1 : ℝ) ∂volume := by
        apply setIntegral_congr_fun hQsMeas
        intro z hz
        exact hϕsmall z hz
      _ = (volume Qs).toReal := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
  have hϕmono : ∫ z' in Qs, ϕ z'.2 ∂volume ≤ ∫ z' in Qm, ϕ z'.2 ∂volume :=
    setIntegral_mono_set hϕInt
      (Filter.Eventually.of_forall fun z => hϕnonneg z.2)
      (Filter.Eventually.of_forall fun z hz => hpiSmallerCylinder_subset hε hε1 hz)
  have hconstInt : IntegrableOn (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) Qm volume :=
    integrableOn_const hQmfin.ne
  have hdefEq :
      ∫ z' in Qm, 1 - ϕ z'.2 ∂volume = (volume Qm).toReal -
        ∫ z' in Qm, ϕ z'.2 ∂volume := by
    rw [integral_sub hconstInt.integrable hϕInt.integrable]
    simp [Measure.real_def, smul_eq_mul]
  have hdefle :
      ∫ z' in Qm, 1 - ϕ z'.2 ∂volume ≤ (volume Qm).toReal - (volume Qs).toReal := by
    rw [hdefEq]
    linarith [hϕmono, hϕEqSmall]
  have hvolM := (GKEK.Internal.Regularity.cylinders (d := d) 1 (by norm_num)
    (-2, GKEK.Phase.mk 0 0)).2.2.2
  have hvolS := (GKEK.Internal.Regularity.cylinders (d := d) (1 - ε) (by linarith)
    (-2, GKEK.Phase.mk 0 0)).2.2.2
  have hvolRatio : (volume Qs).toReal = (1 - ε) ^ N * (volume Qm).toReal := by
    dsimp [Qs, Qm, hpiQminus, unit, N] at hvolM hvolS ⊢
    rw [hvolS, hvolM]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal, pow_nonneg (by linarith : 0 ≤ 1 - ε)]
  have hratio :
      (∫ z' in Qm, 1 - ϕ z'.2 ∂volume) / (volume Qm).toReal ≤
        1 - (1 - ε) ^ N := by
    have hdiv := div_le_div_of_nonneg_right hdefle (le_of_lt hQmreal)
    rw [hvolRatio] at hdiv
    have hEq : ((volume Qm).toReal -
        (1 - ε) ^ N * (volume Qm).toReal) / (volume Qm).toReal =
          1 - (1 - ε) ^ N := by field_simp [hQmreal.ne']
    simpa [hEq] using hdiv
  have hbern := hpiBernoulli hε.le (le_of_lt hε1) N
  have hN : (N : ℝ) = 4 * (d : ℝ) + 2 := by norm_num [N]
  exact hratio.trans (by simpa [hN] using hbern)

private lemma hpiAveragePointwise {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (ϕ : GKEK.Phase d → ℝ) (hϕrange : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ 1)
    (hϕInt : IntegrableOn (fun z' : ℝ × GKEK.Phase d => ϕ z'.2)
      (hpiQminus (d := d)) volume)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hfInt5 : IntegrableOn f (hpiQ5 (d := d)) volume)
    (hfpos5 : ∀ᵐ z ∂volume.restrict (hpiQ5 (d := d)), 0 ≤ f z)
    (hdeficit :
      (∫ z' in hpiQminus (d := d), 1 - ϕ z'.2 ∂volume) /
        (volume (hpiQminus (d := d))).toReal ≤ (4 * (d : ℝ) + 2) * ε)
    {z : ℝ × GKEK.Phase d} (hfz : 0 ≤ f z) :
    max (f z - (∫ z' in hpiQminus (d := d), f z' ∂volume) /
        (volume (hpiQminus (d := d))).toReal) 0 ≤
      max ((∫ z' in hpiQminus (d := d), (f z - f z') * ϕ z'.2 ∂volume) /
        (volume (hpiQminus (d := d))).toReal) 0 +
        (4 * (d : ℝ) + 2) * ε * f z := by
  let Qm := hpiQminus (d := d)
  let V := (volume Qm).toReal
  have hQmfin : volume Qm < (⊤ : ENNReal) := hpiQminus_finite
  have hVpos : 0 < V := by
    exact ENNReal.toReal_pos hpiQminus_pos.ne' hQmfin.ne
  have hfInt : IntegrableOn f Qm volume := hfInt5.mono_set hpiQminus_subset_Q5
  have hfpos : ∀ᵐ z' ∂volume.restrict Qm, 0 ≤ f z' := by
    apply Filter.Eventually.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono_set volume hpiQminus_subset_Q5))
    exact hfpos5
  have hconstInt : IntegrableOn (fun _ : ℝ × GKEK.Phase d => f z) Qm volume :=
    integrableOn_const hQmfin.ne
  have hdiffInt : IntegrableOn (fun z' => f z - f z') Qm volume :=
    hconstInt.sub hfInt
  have hϕAEM : AEStronglyMeasurable (fun z' => ϕ z'.2) (volume.restrict Qm) :=
    hϕInt.integrable.aestronglyMeasurable
  have hϕBound : ∀ᵐ z' ∂volume.restrict Qm, ‖ϕ z'.2‖ ≤ 1 := by
    filter_upwards [] with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (hϕrange z'.2).1]
    exact (hϕrange z'.2).2
  have hweightedInt :
      IntegrableOn (fun z' => (f z - f z') * ϕ z'.2) Qm volume := by
    change Integrable (fun z' => (f z - f z') * ϕ z'.2) (volume.restrict Qm)
    have h := hdiffInt.integrable.bdd_mul hϕAEM hϕBound
    simpa [mul_comm] using h
  have hremInt : IntegrableOn (fun z' => 1 - ϕ z'.2) Qm volume :=
    (integrableOn_const (μ := volume) (s := Qm) hQmfin.ne).sub hϕInt
  have herrInt : IntegrableOn (fun z' => f z * (1 - ϕ z'.2)) Qm volume := by
    change Integrable (fun z' => f z * (1 - ϕ z'.2)) (volume.restrict Qm)
    exact hremInt.integrable.const_mul (f z)
  have hpoint :
      (fun z' => f z - f z') ≤ᵐ[volume.restrict Qm]
        (fun z' => (f z - f z') * ϕ z'.2 + f z * (1 - ϕ z'.2)) := by
    filter_upwards [hfpos] with z' hfz'
    have hϕ₀ := (hϕrange z'.2).1
    have hϕ₁ := (hϕrange z'.2).2
    have hproduct : 0 ≤ f z' * (1 - ϕ z'.2) :=
      mul_nonneg hfz' (sub_nonneg.mpr hϕ₁)
    nlinarith [hproduct]
  have hraw : V * f z - (∫ z' in Qm, f z' ∂volume) ≤
      (∫ z' in Qm, (f z - f z') * ϕ z'.2 ∂volume) +
        f z * (∫ z' in Qm, 1 - ϕ z'.2 ∂volume) := by
    have hmono := setIntegral_mono_ae_restrict hdiffInt
      (hweightedInt.add herrInt) hpoint
    simp only [Pi.add_apply] at hmono
    rw [integral_sub hconstInt.integrable hfInt.integrable,
      integral_add hweightedInt.integrable herrInt.integrable] at hmono
    simpa [V, Measure.real_def, smul_eq_mul, integral_const_mul] using hmono
  have hmean : f z - (∫ z' in Qm, f z' ∂volume) / V ≤
      (∫ z' in Qm, (f z - f z') * ϕ z'.2 ∂volume) / V +
        f z * ((∫ z' in Qm, 1 - ϕ z'.2 ∂volume) / V) := by
    have hdiv := div_le_div_of_nonneg_right hraw (le_of_lt hVpos)
    calc
      f z - (∫ z' in Qm, f z' ∂volume) / V =
          (V * f z - ∫ z' in Qm, f z' ∂volume) / V := by
        field_simp [hVpos.ne']
      _ ≤ ((∫ z' in Qm, (f z - f z') * ϕ z'.2 ∂volume) +
          f z * (∫ z' in Qm, 1 - ϕ z'.2 ∂volume)) / V := hdiv
      _ = (∫ z' in Qm, (f z - f z') * ϕ z'.2 ∂volume) / V +
          f z * ((∫ z' in Qm, 1 - ϕ z'.2 ∂volume) / V) := by
        field_simp [hVpos.ne']
  have herr : f z * ((∫ z' in Qm, 1 - ϕ z'.2 ∂volume) / V) ≤
      (4 * (d : ℝ) + 2) * ε * f z := by
    calc
      f z * ((∫ z' in Qm, 1 - ϕ z'.2 ∂volume) / V) ≤
          f z * ((4 * (d : ℝ) + 2) * ε) :=
            mul_le_mul_of_nonneg_left hdeficit hfz
      _ = (4 * (d : ℝ) + 2) * ε * f z := by ring
  have hsum : f z - (∫ z' in Qm, f z' ∂volume) / V ≤
      (∫ z' in Qm, (f z - f z') * ϕ z'.2 ∂volume) / V +
        (4 * (d : ℝ) + 2) * ε * f z := hmean.trans (add_le_add le_rfl herr)
  have herrnonneg : 0 ≤ (4 * (d : ℝ) + 2) * ε * f z := by
    positivity
  by_cases hb :
      (∫ z' in Qm, (f z - f z') * ϕ z'.2 ∂volume) / V ≤ 0
  · rw [max_eq_right hb]
    apply max_le
    · linarith [hsum]
    · simpa using herrnonneg
  · have hbpos : 0 ≤
        (∫ z' in Qm, (f z - f z') * ϕ z'.2 ∂volume) / V := le_of_not_ge hb
    rw [max_eq_left hbpos]
    apply max_le
    · exact hsum
    · positivity

/-- The cutoff step in the proof of the kinetic Poincaré inequality with error: a smooth compactly
supported cutoff gives the past-average comparison on the unit kinetic cylinder. -/
theorem hpiCutoffEstimate {d : ℕ} :
    ∃ C Cϕ : ℝ, 0 < C ∧ 0 < Cϕ ∧ ∀ (ε : ℝ), (hε : 0 < ε) → ε < 1 →
      ∃ (ϕ : GKEK.Phase d → ℝ), ContDiff ℝ ∞ ϕ ∧ HasCompactSupport ϕ ∧
        Function.support ϕ ⊆ {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1} ∧
        (∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ 1) ∧
        (∀ y, ‖y.q‖ ≤ 1 - ε → ‖y.p‖ ≤ 1 - ε → ϕ y = 1) ∧
        (∀ y, ‖fderiv ℝ ϕ y‖ ≤ Cϕ / ε) ∧
        ∀ (f : ℝ × GKEK.Phase d → ℝ),
          IntegrableOn f
            (GKEK.kineticCylinder (d := d) 5 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) volume →
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder (d := d) 5 (by norm_num)
              (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
          let Qminus : Set (ℝ × GKEK.Phase d) :=
            GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (-2, GKEK.Phase.mk 0 0)
          let Qone : Set (ℝ × GKEK.Phase d) :=
            GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)
          ∀ᵐ z ∂volume.restrict Qone,
            max (f z - (∫ z' in Qminus, f z' ∂volume) / (volume Qminus).toReal) 0 ≤
              max ((∫ z' in Qminus, (f z - f z') * ϕ z'.2 ∂volume) /
                (volume Qminus).toReal) 0 + C * ε * f z := by
  obtain ⟨M, hM, hTlip⟩ := hpiSmoothTransitionLipschitz
  refine ⟨4 * (d : ℝ) + 2, 2 * M, by positivity, mul_pos (by norm_num) hM, ?_⟩
  intro ε hε hε1
  let ϕ : GKEK.Phase d → ℝ := hpiPhaseCutoff ε
  have hϕsmooth : ContDiff ℝ ∞ ϕ := hpiPhaseCutoff_contDiff hε hε1
  have hϕcont : Continuous ϕ := hϕsmooth.continuous
  have hϕnonneg : ∀ y, 0 ≤ ϕ y := hpiPhaseCutoff_nonneg
  have hϕle : ∀ y, ϕ y ≤ 1 := hpiPhaseCutoff_le_one
  have hϕrange : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ 1 := fun y => ⟨hϕnonneg y, hϕle y⟩
  have hϕcompact : HasCompactSupport ϕ := hpiPhaseCutoff_hasCompactSupport hε
  have hϕsupport : Function.support ϕ ⊆
      {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1} :=
    hpiPhaseCutoff_support_subset hε
  have hϕinner : ∀ y, ‖y.q‖ ≤ 1 - ε → ‖y.p‖ ≤ 1 - ε → ϕ y = 1 := by
    intro y hq hp
    exact hpiPhaseCutoff_eq_one hε hq hp
  have hϕlip : LipschitzWith
      ((Real.toNNReal M * Real.toNNReal ε⁻¹) +
        (Real.toNNReal M * Real.toNNReal ε⁻¹)) ϕ :=
    hpiPhaseCutoff_lipschitz hε hTlip
  have hderivBound : ∀ y, ‖fderiv ℝ ϕ y‖ ≤ (2 * M) / ε := by
    intro y
    have hLipBound := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hϕlip
    have hMcoe : (Real.toNNReal M : ℝ) = M := Real.coe_toNNReal M hM.le
    have hecoe : (Real.toNNReal ε⁻¹ : ℝ) = ε⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr hε.le)
    have hbound : ‖fderiv ℝ ϕ y‖ ≤ M * ε⁻¹ + M * ε⁻¹ := by
      simpa [NNReal.coe_add, NNReal.coe_mul, hMcoe, hecoe] using hLipBound
    calc
      ‖fderiv ℝ ϕ y‖ ≤ M * ε⁻¹ + M * ε⁻¹ := hbound
      _ = (2 * M) / ε := by field_simp [hε.ne']; ring
  refine ⟨ϕ, hϕsmooth, hϕcompact, hϕsupport, hϕrange, hϕinner, hderivBound, ?_⟩
  intro f hfInt hfpos
  change ∀ᵐ z ∂volume.restrict (hpiQone (d := d)),
    max (f z - (∫ z' in hpiQminus (d := d), f z' ∂volume) /
      (volume (hpiQminus (d := d))).toReal) 0 ≤
    max ((∫ z' in hpiQminus (d := d), (f z - f z') * ϕ z'.2 ∂volume) /
      (volume (hpiQminus (d := d))).toReal) 0 + (4 * (d : ℝ) + 2) * ε * f z
  have hϕInt : IntegrableOn
      (fun z' : ℝ × GKEK.Phase d => ϕ z'.2) (hpiQminus (d := d)) volume := by
    refine IntegrableOn.of_bound hpiQminus_finite
      ((hϕcont.comp continuous_snd).aestronglyMeasurable.restrict) 1 ?_
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hϕnonneg z.2)]
    exact hϕle z.2
  have hdeficit :
      (∫ z' in hpiQminus (d := d), 1 - ϕ z'.2 ∂volume) /
        (volume (hpiQminus (d := d))).toReal ≤ (4 * (d : ℝ) + 2) * ε :=
    hpiCutoffDeficit_bound hε hε1 ϕ hϕcont hϕnonneg hϕle
      (fun z hz => hpiSmallPhaseCutoff_eq_one hε hε1 hz)
  have hfposOne : ∀ᵐ z ∂volume.restrict (hpiQone (d := d)), 0 ≤ f z :=
    Filter.Eventually.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono_set volume hpiQone_subset_Q5)) hfpos
  filter_upwards [hfposOne] with z hfz
  exact hpiAveragePointwise hε ϕ hϕrange hϕInt f hfInt hfpos hdeficit hfz

end GKEK.Internal.Regularity
