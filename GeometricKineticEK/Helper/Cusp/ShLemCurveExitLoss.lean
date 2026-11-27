/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Exit loss for a positive-speed cusp centerline

The exit loss step in the proof of Lemma (sh:lem:curve). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace GKEK.Internal.Cusp

private lemma cuspCurveExitLoss_profilePositive (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ : ℝ} (hδ : 0 < δ) : ∀ t ∈ Ioo 0 δ, 0 < f t := by
  have hpositiveEventually : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
    filter_upwards [hsharp.eventually_gt_atTop 0, self_mem_nhdsWithin] with t hratio ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hratio' : 0 < f t / t ^ 2 := by simpa using hratio
    exact (div_pos_iff_of_pos_right ht2).mp hratio'
  intro t ht
  have hnebot : NeBot (𝓝[Ioo 0 δ] (0 : ℝ)) := left_nhdsWithin_Ioo_neBot hδ
  have hnear : ∀ᶠ s in 𝓝[Ioo 0 δ] (0 : ℝ), 0 < f s :=
    hpositiveEventually.filter_mono (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  have hlessNhds : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s < t := Iio_mem_nhds ht.1
  have hless : ∀ᶠ s in 𝓝[Ioo 0 δ] (0 : ℝ), s < t :=
    hlessNhds.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ s : ℝ in 𝓝[Ioo 0 δ] (0 : ℝ), s ∈ Ioo 0 δ := self_mem_nhdsWithin
  have hcombined : ∀ᶠ s : ℝ in 𝓝[Ioo 0 δ] (0 : ℝ),
      0 < f s ∧ s < t ∧ s ∈ Ioo 0 δ := by
    filter_upwards [hnear, hless, hmem] with s hs hst hsIoo
    exact ⟨hs, hst, hsIoo⟩
  obtain ⟨s, hs⟩ := @Filter.Eventually.exists ℝ
    (fun s => 0 < f s ∧ s < t ∧ s ∈ Ioo 0 δ) (𝓝[Ioo 0 δ] (0 : ℝ)) hnebot hcombined
  have hsecant := hconvex.secant_mono (a := 0) (x := s) (y := t)
    (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t) (ne_of_gt hs.2.2.1)
    (ne_of_gt ht.1) hs.2.1.le
  have hsecant' : f s / s ≤ f t / t := by simpa [hzero] using hsecant
  have hratio : 0 < f s / s := div_pos hs.1 hs.2.2.1
  have hratio' : 0 < f t / t := hratio.trans_le hsecant'
  exact (div_pos_iff_of_pos_right ht.1).mp hratio'

private lemma cuspCurveExitLoss_actionPositive (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ : ℝ} (hδ : 0 < δ) : 0 < cuspProfileAction f δ := by
  have hfcont : Continuous f := continuousOn_univ.mp (hconvex.continuousOn isOpen_univ)
  have hsqrtcont : Continuous (fun t => Real.sqrt (f t)) := Real.continuous_sqrt.comp hfcont
  have hpos := cuspCurveExitLoss_profilePositive f hconvex hzero hsharp hδ
  have hposIntegral := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hsqrtcont.intervalIntegrable 0 δ) (fun t ht => Real.sqrt_pos.2 (hpos t ht)) hδ
  rw [cuspProfileAction, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ.le]
  exact hposIntegral

private lemma cuspCurveExitLoss_actionInterval (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    cuspProfileAction f δ = ∫ t in (0 : ℝ)..δ, Real.sqrt (f t) := by
  rw [cuspProfileAction, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ]

/-- Proves the exit loss step in the proof of Lemma (sh:lem:curve): a positive-speed centerline
loses a fixed fraction of the cusp action at every fixed exit point. -/
theorem cuspCurveExitLoss {f : ℝ → ℝ} (hfConvex : ConvexOn ℝ Set.univ f)
    (hf0 : f 0 = 0) (hfNonneg : ∀ t, 0 ≤ f t)
    (hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop)
    (P γ δ₀ c C ε₀ : ℝ) (hP : 0 < P) (hγ : 0 < γ) (_hδ₀ : 0 < δ₀) (hc : 0 < c)
    (_hC : 0 < C) (hε₀ : 0 < ε₀) (Ebar : ℝ → ℝ → ℝ)
    (hcurve : ∀ ε ∈ Ioo 0 ε₀, Ebar ε 0 = ε * P ^ 2 / 2 ∧
      ∀ t ∈ Icc 0 δ₀, HasDerivAt (Ebar ε)
        (γ * (ε / Real.sqrt (2 * (Ebar ε t + f t)) -
          Real.sqrt (2 * (Ebar ε t + f t)))) t)
    (hspeed : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀,
      c * (ε + f t) ≤ 2 * (Ebar ε t + f t) ∧
      2 * (Ebar ε t + f t) ≤ C * (ε + f t) ∧
      0 < Real.sqrt (2 * (Ebar ε t + f t))) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ εδ, 0 < εδ ∧
      ∀ ε ∈ Ioo 0 (min ε₀ εδ), Ebar ε δ ≤ -c₁ * γ * cuspProfileAction f δ := by
  let c₁ : ℝ := Real.sqrt c / 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₁, hc₁, ?_⟩
  intro δ hδ
  have hδpos : 0 < δ := hδ.1
  have hδle : δ ≤ δ₀ := hδ.2
  have hActionPos := cuspCurveExitLoss_actionPositive f hfConvex hf0 hsharp hδpos
  let M : ℝ := γ * Real.sqrt c * cuspProfileAction f δ / 2
  have hM : 0 < M := by dsimp [M]; positivity
  let r : ℝ := M * Real.sqrt c / (2 * (γ * δ + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  let εδ : ℝ := min ε₀ (min (M / (P ^ 2 + 1)) (r ^ 2))
  have hεδ : 0 < εδ := by
    dsimp [εδ]
    exact lt_min hε₀ (lt_min (div_pos hM (by positivity)) (by positivity))
  refine ⟨εδ, hεδ, ?_⟩
  intro ε hε
  have hεpos : 0 < ε := hε.1
  have hεsmall : ε < εδ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hε_lt_ε₀ : ε < ε₀ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεbounds : ε < M / (P ^ 2 + 1) ∧ ε < r ^ 2 := by
    have hinner : ε < min (M / (P ^ 2 + 1)) (r ^ 2) :=
      lt_of_lt_of_le hεsmall (min_le_right _ _)
    exact ⟨lt_of_lt_of_le hinner (min_le_left _ _),
      lt_of_lt_of_le hinner (min_le_right _ _)⟩
  have hεinitial : ε * P ^ 2 / 2 ≤ M / 2 := by
    have hprod : ε * (P ^ 2 + 1) < M := (lt_div_iff₀ (by positivity)).mp hεbounds.1
    nlinarith [hprod]
  have hεroot : Real.sqrt ε < r := by
    have hεr2 : ε < r ^ 2 := hεbounds.2
    calc
      Real.sqrt ε < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt hεpos.le hεr2
      _ = r := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hthermal : δ * (γ * Real.sqrt ε / Real.sqrt c) ≤ M / 2 := by
    have hden : 0 < γ * δ + 1 := by positivity
    have hrootMul : (γ * δ + 1) * Real.sqrt ε < M * Real.sqrt c / 2 := by
      calc
        (γ * δ + 1) * Real.sqrt ε < (γ * δ + 1) * r :=
          mul_lt_mul_of_pos_left hεroot hden
        _ = M * Real.sqrt c / 2 := by
          dsimp [r]
          field_simp
    have hnum : γ * δ * Real.sqrt ε ≤ M * Real.sqrt c / 2 := by
      have hsqrtNonneg : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
      nlinarith [hrootMul]
    calc
      δ * (γ * Real.sqrt ε / Real.sqrt c) = γ * δ * Real.sqrt ε / Real.sqrt c := by ring
      _ ≤ M / 2 := (div_le_iff₀ (Real.sqrt_pos.2 hc)).2 (by nlinarith [hnum])
  have hinitialCurve := (hcurve ε ⟨hεpos, hε_lt_ε₀⟩).1
  have hderiv : ∀ t ∈ Icc 0 δ,
      HasDerivAt (Ebar ε)
        (γ * (ε / Real.sqrt (2 * (Ebar ε t + f t)) -
          Real.sqrt (2 * (Ebar ε t + f t)))) t := by
    intro t ht
    apply (hcurve ε ⟨hεpos, hε_lt_ε₀⟩).2 t
    exact ⟨ht.1, ht.2.trans hδle⟩
  let p : ℝ → ℝ := fun t => Real.sqrt (2 * (Ebar ε t + f t))
  let g : ℝ → ℝ := fun t => γ * (ε / p t - p t)
  have hEcont : ContinuousOn (Ebar ε) (Icc 0 δ) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact (hderiv t ht).continuousAt
  have hfcont : Continuous f := continuousOn_univ.mp (hfConvex.continuousOn isOpen_univ)
  have hpcont : ContinuousOn p (Icc 0 δ) := by
    dsimp [p]
    fun_prop
  have hpne : ∀ t ∈ Icc 0 δ, p t ≠ 0 := by
    intro t ht
    exact (hspeed ε ⟨hεpos, hε_lt_ε₀⟩ t ⟨ht.1, ht.2.trans hδle⟩).2.2.ne'
  have hgcont : ContinuousOn g (Icc 0 δ) := by
    dsimp [g]
    exact continuousOn_const.mul ((continuousOn_const.div hpcont hpne).sub hpcont)
  have hrootfcont : Continuous (fun t => Real.sqrt (f t)) := Real.continuous_sqrt.comp hfcont
  have hbasecont : Continuous
      (fun t => γ * Real.sqrt ε / Real.sqrt c - γ * Real.sqrt c * Real.sqrt (f t)) := by
    fun_prop
  have hgint : IntervalIntegrable g volume 0 δ := hgcont.intervalIntegrable_of_Icc hδpos.le
  have hbaseint : IntervalIntegrable
      (fun t => γ * Real.sqrt ε / Real.sqrt c - γ * Real.sqrt c * Real.sqrt (f t)) volume 0 δ :=
    hbasecont.intervalIntegrable 0 δ
  have hderiv' : ∀ t ∈ Ioo 0 δ, HasDerivAt (Ebar ε) (g t) t := by
    intro t ht
    have htδ : t ∈ Icc 0 δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    simpa [g, p] using hderiv t htδ
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδpos.le hEcont
    hderiv' hgint
  have hpoint : ∀ t ∈ Icc 0 δ,
      g t ≤ γ * Real.sqrt ε / Real.sqrt c - γ * Real.sqrt c * Real.sqrt (f t) := by
    intro t ht
    have hs := hspeed ε ⟨hεpos, hε_lt_ε₀⟩ t ⟨ht.1, ht.2.trans hδle⟩
    have hp : 0 < p t := hs.2.2
    have hrootε : Real.sqrt (c * ε) ≤ p t := by
      have hbase : c * ε ≤ 2 * (Ebar ε t + f t) := by
        have hf_t := hfNonneg t
        nlinarith [hs.1]
      calc
        Real.sqrt (c * ε) ≤ Real.sqrt (2 * (Ebar ε t + f t)) := Real.sqrt_le_sqrt hbase
        _ = p t := rfl
    have hrootεPos : 0 < Real.sqrt (c * ε) := Real.sqrt_pos.2 (mul_pos hc hεpos)
    have hrootc : Real.sqrt (c * ε) = Real.sqrt c * Real.sqrt ε := Real.sqrt_mul hc.le ε
    have hinv : ε / p t ≤ Real.sqrt ε / Real.sqrt c := by
      calc
        ε / p t ≤ ε / Real.sqrt (c * ε) :=
          (div_le_div_iff₀ hp hrootεPos).2 (mul_le_mul_of_nonneg_left hrootε hεpos.le)
        _ = Real.sqrt ε / Real.sqrt c := by
          rw [hrootc]
          field_simp [ne_of_gt (Real.sqrt_pos.2 hc), ne_of_gt (Real.sqrt_pos.2 hεpos)]
          nlinarith [Real.mul_self_sqrt hεpos.le]
    have hrootf : Real.sqrt c * Real.sqrt (f t) ≤ p t := by
      have hcf : 0 ≤ f t := hfNonneg t
      have hrad : c * f t ≤ 2 * (Ebar ε t + f t) := by
        have hbase := hs.1
        nlinarith [hcf, hεpos.le]
      calc
        Real.sqrt c * Real.sqrt (f t) = Real.sqrt (c * f t) := by rw [Real.sqrt_mul hc.le]
        _ ≤ Real.sqrt (2 * (Ebar ε t + f t)) := Real.sqrt_le_sqrt hrad
        _ = p t := rfl
    have hthermalPoint : γ * (ε / p t) ≤ γ * (Real.sqrt ε / Real.sqrt c) :=
      mul_le_mul_of_nonneg_left hinv hγ.le
    have hfrictionPoint : γ * (Real.sqrt c * Real.sqrt (f t)) ≤ γ * p t :=
      mul_le_mul_of_nonneg_left hrootf hγ.le
    calc
      g t = γ * (ε / p t) - γ * p t := by dsimp [g]; ring
      _ ≤ γ * (Real.sqrt ε / Real.sqrt c) -
          γ * (Real.sqrt c * Real.sqrt (f t)) := by linarith
      _ = γ * Real.sqrt ε / Real.sqrt c - γ * Real.sqrt c * Real.sqrt (f t) := by ring
  have hmono := intervalIntegral.integral_mono_on hδpos.le hgint hbaseint hpoint
  have hbaseIntegral :
      ∫ t in (0 : ℝ)..δ,
        (γ * Real.sqrt ε / Real.sqrt c - γ * Real.sqrt c * Real.sqrt (f t)) ∂volume =
        δ * (γ * Real.sqrt ε / Real.sqrt c) -
          γ * Real.sqrt c * cuspProfileAction f δ := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) 
      ((hrootfcont.const_mul (γ * Real.sqrt c)).intervalIntegrable 0 δ)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      ← cuspCurveExitLoss_actionInterval f hδpos.le]
    ring
  have henergy : Ebar ε δ - Ebar ε 0 ≤
      δ * (γ * Real.sqrt ε / Real.sqrt c) -
        γ * Real.sqrt c * cuspProfileAction f δ := by
    rw [← hFTC]
    exact hmono.trans_eq hbaseIntegral
  have henergy' : Ebar ε δ ≤ ε * P ^ 2 / 2 +
      δ * (γ * Real.sqrt ε / Real.sqrt c) -
        γ * Real.sqrt c * cuspProfileAction f δ := by
    rw [hinitialCurve] at henergy
    linarith
  have henergy'' : Ebar ε δ ≤ -c₁ * γ * cuspProfileAction f δ := by
    calc
      Ebar ε δ ≤ M / 2 + M / 2 - γ * Real.sqrt c * cuspProfileAction f δ := by
        linarith [henergy', hεinitial, hthermal]
      _ = -c₁ * γ * cuspProfileAction f δ := by
        dsimp [c₁, M]
        ring
  exact henergy''

end GKEK.Internal.Cusp

end
