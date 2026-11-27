/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Smooth increasing extensions of interval parameters
-/

@[expose] public section

open Filter Set
open MeasureTheory
open scoped ContDiff Topology

namespace GKEK.Internal.Diffusive

/-- The access tube step in the proof of Lemma (cg:lem:component-access): extend a smooth parameter
with positive derivative on a compact interval to a global smooth increasing diffeomorphism. -/
theorem accessTubeExtendIncreasingParameter (c : ℝ) (hc : 0 < c) (p : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p)
    (hp' : ∀ t ∈ Icc (0 : ℝ) c, 0 < deriv p t) :
    ∃ p' inv : ℝ → ℝ, ContDiff ℝ ∞ p' ∧ ContDiff ℝ ∞ inv ∧ StrictMono p' ∧
      StrictMono inv ∧ (∀ x, 0 < deriv inv x) ∧ Function.LeftInverse inv p' ∧
      Function.RightInverse inv p' ∧ EqOn p' p (Icc 0 c) := by
  classical
  have hpderiv : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.mp hp).2
  have hdpcont : Continuous (deriv p) := hp.continuous_deriv (by simp)
  let U : Set ℝ := {x | 0 < deriv p x}
  have hUopen : IsOpen U := isOpen_lt continuous_const hdpcont
  have hU0 : (0 : ℝ) ∈ U := hp' 0 ⟨le_rfl, hc.le⟩
  have hUc : c ∈ U := hp' c ⟨hc.le, le_rfl⟩
  obtain ⟨r0, hr0, hball0⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hU0)
  obtain ⟨rc, hrc, hballc⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hUc)
  let ε : ℝ := min r0 rc / 2
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hε0 : ε < r0 := by
    dsimp [ε]
    have := min_le_left r0 rc
    linarith
  have hεc : ε < rc := by
    dsimp [ε]
    have := min_le_right r0 rc
    linarith
  let bump : ContDiffBump (c / 2) :=
    ⟨c / 2 + ε / 2, c / 2 + ε, by positivity, by linarith⟩
  let χ : ℝ → ℝ := bump
  have hχsmooth : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    exact bump.contDiff
  have hχrange (x : ℝ) : χ x ∈ Icc (0 : ℝ) 1 := by
    dsimp [χ]
    exact ⟨bump.nonneg, bump.le_one⟩
  have hχone (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c) : χ x = 1 := by
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    have habs : |x - c / 2| ≤ c / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp [bump]
    linarith
  have hχsupport (x : ℝ) (hx : χ x ≠ 0) : x ∈ Metric.ball (c / 2) bump.rOut := by
    have hmem : x ∈ Function.support bump := by
      change bump x ≠ 0
      simpa [χ] using hx
    simpa [bump.support_eq] using hmem
  have hleft (x : ℝ) (hx : x ∈ Metric.ball (c / 2) bump.rOut) : -ε < x := by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    dsimp [bump] at hx
    rw [abs_lt] at hx
    linarith
  have hright (x : ℝ) (hx : x ∈ Metric.ball (c / 2) bump.rOut) : x < c + ε := by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    dsimp [bump] at hx
    rw [abs_lt] at hx
    linarith
  have hderivpos (x : ℝ) (hχx : χ x ≠ 0) : 0 < deriv p x := by
    have hxball := hχsupport x hχx
    have hxleft := hleft x hxball
    have hxright := hright x hxball
    by_cases hx0 : x < 0
    · have hxball0 : x ∈ Metric.ball 0 r0 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hx0]
        linarith
      exact hball0 hxball0
    · by_cases hxc : x ≤ c
      · exact hp' x ⟨le_of_not_gt hx0, hxc⟩
      · have hxc' : c < x := lt_of_not_ge hxc
        have hxballc : x ∈ Metric.ball c rc := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxc')]
          linarith
        exact hballc hxballc
  let q : ℝ → ℝ := fun x => 1 - χ x + χ x * deriv p x
  have hqcontdiff : ContDiff ℝ ∞ q := by
    dsimp [q]
    exact contDiff_const.sub hχsmooth |>.add (hχsmooth.mul hpderiv)
  have hqcont : Continuous q := hqcontdiff.continuous
  have hqpos (x : ℝ) : 0 < q x := by
    have hrange := hχrange x
    by_cases hχzero : χ x = 0
    · simp [q, hχzero]
    · have hdp : 0 < deriv p x := hderivpos x hχzero
      by_cases hχeq : χ x = 1
      · simp [q, hχeq, hdp]
      · have hχlt : χ x < 1 := lt_of_le_of_ne hrange.2 hχeq
        have hmul : 0 ≤ χ x * deriv p x := mul_nonneg hrange.1 hdp.le
        dsimp [q]
        linarith
  have hqeq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c) : q x = deriv p x := by
    simp [q, hχone x hx]
  have hχzero_left (x : ℝ) (hx : x ≤ -ε) : χ x = 0 := by
    apply bump.zero_of_le_dist
    rw [Real.dist_eq]
    have hx' : x - c / 2 ≤ -(c / 2 + ε) := by linarith
    have hx'' : x - c / 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hx'']
    dsimp [bump]
    linarith
  have hχzero_right (x : ℝ) (hx : c + ε ≤ x) : χ x = 0 := by
    apply bump.zero_of_le_dist
    rw [Real.dist_eq]
    have hx' : c / 2 + ε ≤ x - c / 2 := by linarith
    have hx'' : 0 ≤ x - c / 2 := by linarith
    rw [abs_of_nonneg hx'']
    dsimp [bump]
    linarith
  have hqone_left (x : ℝ) (hx : x ≤ -ε) : q x = 1 := by
    simp [q, hχzero_left x hx]
  have hqone_right (x : ℝ) (hx : c + ε ≤ x) : q x = 1 := by
    simp [q, hχzero_right x hx]
  let F : ℝ → ℝ := fun x => p 0 + ∫ t in (0 : ℝ)..x, q t
  have hFderiv (x : ℝ) : HasDerivAt F (q x) x := by
    have hi : IntervalIntegrable q volume 0 x := hqcont.intervalIntegrable _ _
    have hm : StronglyMeasurableAtFilter q (𝓝 x) volume :=
      hqcont.stronglyMeasurableAtFilter volume (𝓝 x)
    have hd : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, q t) (q x) x :=
      intervalIntegral.integral_hasDerivAt_right hi hm (hqcont.continuousAt)
    simpa [F] using hd.const_add (p 0)
  have hFdiff : Differentiable ℝ F := fun x => (hFderiv x).differentiableAt
  have hFderiv_eq (x : ℝ) : deriv F x = q x := (hFderiv x).deriv
  have hFsmooth : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨hFdiff, ?_⟩
    have hderivF : deriv F = q := funext hFderiv_eq
    rw [hderivF]
    exact hqcontdiff
  have hFmono : StrictMono F := strictMono_of_deriv_pos (by
    intro x
    rw [hFderiv_eq]
    exact hqpos x)
  have hF0 : F 0 = p 0 := by simp [F]
  have hF_eq_p (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c) : F x = p x := by
    have hqx : ∫ t in (0 : ℝ)..x, q t = ∫ t in (0 : ℝ)..x, deriv p t := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply hqeq t
      rw [uIcc_of_le hx.1] at ht
      exact ⟨ht.1, le_trans ht.2 hx.2⟩
    have hpOn : ContDiffOn ℝ 1 p (Icc (0 : ℝ) x) :=
      ((contDiffOn_univ.mpr hp).of_le (by simp)).mono (by intro t ht; exact Set.mem_univ t)
    have hpftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc hpOn hx.1
    dsimp [F]
    rw [hqx]
    have hpEq : ∫ t in (0 : ℝ)..x, deriv p t = p x - p 0 := by linarith [hpftc]
    rw [hpEq]
    ring
  have hFtail_left (x : ℝ) (hx : x ≤ -ε) : F x = F (-ε) + (x - (-ε)) := by
    have hi₁ : IntervalIntegrable q volume 0 (-ε) := hqcont.intervalIntegrable _ _
    have hi₂ : IntervalIntegrable q volume (-ε) x := hqcont.intervalIntegrable _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    have hconst : ∫ t in (-ε)..x, q t = x - (-ε) := by
      calc
        _ = ∫ t in (-ε)..x, (fun _ : ℝ => (1 : ℝ)) t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_ge hx] at ht
          exact hqone_left t ht.2
        _ = x - (-ε) := by simp
    dsimp [F]
    rw [← hsplit, hconst]
    ring
  have hFtail_right (x : ℝ) (hx : c + ε ≤ x) : F x = F (c + ε) + (x - (c + ε)) := by
    have hi₁ : IntervalIntegrable q volume 0 (c + ε) := hqcont.intervalIntegrable _ _
    have hi₂ : IntervalIntegrable q volume (c + ε) x := hqcont.intervalIntegrable _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    have hconst : ∫ t in (c + ε)..x, q t = x - (c + ε) := by
      calc
        _ = ∫ t in (c + ε)..x, (fun _ : ℝ => (1 : ℝ)) t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hx] at ht
          exact hqone_right t (by linarith [ht.1])
        _ = x - (c + ε) := by simp
    dsimp [F]
    rw [← hsplit, hconst]
    ring
  have hFsurj : Function.Surjective F := by
    intro y
    let N : ℝ := |F (-ε) - y| + |F (c + ε) - y| + 1
    let x₁ : ℝ := -ε - N
    let x₂ : ℝ := c + ε + N
    have hN : 0 < N := by dsimp [N]; positivity
    have hx₁ : x₁ ≤ -ε := by dsimp [x₁]; linarith
    have hx₂ : c + ε ≤ x₂ := by dsimp [x₂]; linarith
    have hleft : F x₁ < y := by
      rw [hFtail_left x₁ hx₁]
      dsimp [x₁, N]
      have h₁ := le_abs_self (F (-ε) - y)
      have h₂ := abs_nonneg (F (c + ε) - y)
      nlinarith
    have hright : y < F x₂ := by
      rw [hFtail_right x₂ hx₂]
      dsimp [x₂, N]
      have h₁ : y - F (c + ε) ≤ |F (c + ε) - y| := by
        simpa [abs_sub_comm] using (le_abs_self (y - F (c + ε)))
      have h₂ := abs_nonneg (F (-ε) - y)
      nlinarith
    have hx₁₂ : x₁ ≤ x₂ := by
      dsimp [x₁, x₂]
      linarith [hc, hε, hN]
    have hy : y ∈ Icc (F x₁) (F x₂) := ⟨hleft.le, hright.le⟩
    obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc hx₁₂ hFsmooth.continuous.continuousOn hy
    exact ⟨x, hFx⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective F ⟨hFmono.injective, hFsurj⟩
  let inv : ℝ → ℝ := e.symm
  have hinv_left : Function.LeftInverse inv F := by
    intro y
    exact e.symm_apply_apply y
  have hinv_right : Function.RightInverse inv F := by
    intro x
    exact e.apply_symm_apply x
  have hinvmono : StrictMono inv := by
    intro x y hxy
    have hfx : F (inv x) = x := hinv_right x
    have hfy : F (inv y) = y := hinv_right y
    apply lt_of_not_ge
    intro hyx
    have : F (inv y) ≤ F (inv x) := hFmono.monotone hyx
    rw [hfx, hfy] at this
    exact (not_le_of_gt hxy) this
  have hinvsmooth : ContDiff ℝ ∞ inv := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := inv y
    have hxy : F x = y := hinv_right y
    have hFx : HasDerivAt F (deriv F x) x := by
      simpa only [hFderiv_eq] using hFderiv x
    have hFstrict : HasStrictDerivAt F (deriv F x) x :=
      hFsmooth.contDiffAt.hasStrictDerivAt hFx (by simp)
    have hne : deriv F x ≠ 0 := by rw [hFderiv_eq]; exact (hqpos x).ne'
    let E : ℝ ≃L[ℝ] ℝ :=
      (ContinuousLinearEquiv.unitsEquivAut ℝ) (Units.mk0 (deriv F x) hne)
    have hE : HasFDerivAt F (E : ℝ →L[ℝ] ℝ) x :=
      (hFstrict.hasStrictFDerivAt_equiv hne).hasFDerivAt
    have hlocalSmooth : ContDiffAt ℝ ∞
        (hFsmooth.contDiffAt.localInverse hE (by simp)) y := by
      have hlocal := hFsmooth.contDiffAt.to_localInverse hE (by simp)
      simpa [hxy] using hlocal
    have hlocalEq : ∀ᶠ z in 𝓝 y,
        inv z = hFsmooth.contDiffAt.localInverse hE (by simp) z := by
      have hleft' : ∀ᶠ z in 𝓝 x, inv (F z) = z := Filter.Eventually.of_forall hinv_left
      have heq := (hFstrict.hasStrictFDerivAt_equiv hne).localInverse_unique hleft'
      simpa [hxy, E, ContDiffAt.localInverse] using heq
    exact hlocalSmooth.congr_of_eventuallyEq hlocalEq
  have hinvderivpos (x : ℝ) : 0 < deriv inv x := by
    have hcomp : HasDerivAt (F ∘ inv) (q (inv x) * deriv inv x) x :=
      (hFderiv (inv x)).comp x
        (hinvsmooth.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have hcomp_eq : F ∘ inv = id := funext hinv_right
    rw [hcomp_eq] at hcomp
    have hmul : q (inv x) * deriv inv x = 1 := by
      simpa using hcomp.deriv.symm
    have := hqpos (inv x)
    nlinarith
  refine ⟨F, inv, hFsmooth, hinvsmooth, hFmono, hinvmono, hinvderivpos,
    hinv_left, hinv_right, ?_⟩
  intro x hx
  exact hF_eq_p x hx

end GKEK.Internal.Diffusive
