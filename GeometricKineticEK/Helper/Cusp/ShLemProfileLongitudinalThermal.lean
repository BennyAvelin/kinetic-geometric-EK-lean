/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Longitudinal thermal profile estimate

The longitudinal thermal step in the proof of Lemma (sh:lem:profile), with. Rescaling by
`t = sqrt ε * u` gives pointwise convergence to zero and an integrable majorant obtained from
quadratic growth near zero and convexity away from zero. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace GKEK.Internal.Cusp

private def profileLongitudinalCore (f : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  (1 + f (Real.sqrt ε * u) / ε)⁻¹

private def profileLongitudinalKernel (f : ℝ → ℝ) (δ ε u : ℝ) : ℝ :=
  (Set.Ioc 0 (δ / Real.sqrt ε)).indicator (profileLongitudinalCore f ε) u

private lemma profileLongitudinalRescale (f : ℝ → ℝ) (δ ε : ℝ) (hδ : 0 < δ)
    (hε : 0 < ε) :
    Real.sqrt ε * ∫ t in Set.Icc (0 : ℝ) δ, (ε + f t)⁻¹ ∂volume =
      ∫ u, profileLongitudinalKernel f δ ε u ∂volume := by
  let r : ℝ := Real.sqrt ε
  let B : ℝ := δ / r
  let g : ℝ → ℝ := fun t => (ε + f t)⁻¹
  have hr : 0 < r := by dsimp [r]; exact Real.sqrt_pos.mpr hε
  have hB : 0 < B := by dsimp [B]; exact div_pos hδ hr
  have hsub := intervalIntegral.integral_comp_mul_right
    (f := fun t => ε * g t) (a := 0) (b := B) (c := r) hr.ne'
  have hscale : r * ∫ t in Set.Icc (0 : ℝ) δ, g t ∂volume =
      ∫ u in (0 : ℝ)..B, ε * g (u * r) ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ.le]
    rw [hsub]
    dsimp [B]
    rw [zero_mul, div_mul_cancel₀ δ hr.ne']
    rw [intervalIntegral.integral_const_mul]
    have hrsq : r ^ 2 = ε := by
      dsimp [r]
      exact Real.sq_sqrt (le_of_lt hε)
    have hcancel : r⁻¹ * ε = r := by
      rw [← hrsq]
      field_simp [hr.ne']
    change r * ∫ t in (0 : ℝ)..δ, g t ∂volume =
      r⁻¹ * (ε * ∫ t in (0 : ℝ)..δ, g t ∂volume)
    calc
      r * ∫ t in (0 : ℝ)..δ, g t ∂volume =
          (r⁻¹ * ε) * ∫ t in (0 : ℝ)..δ, g t ∂volume := by rw [hcancel]
      _ = r⁻¹ * (ε * ∫ t in (0 : ℝ)..δ, g t ∂volume) := by ring
  have hcore : ∀ u, ε * g (u * r) = profileLongitudinalCore f ε u := by
    intro u
    have hden : ε + f (r * u) = ε * (1 + f (r * u) / ε) := by
      field_simp
    change ε * (ε + f (u * r))⁻¹ = (1 + f (Real.sqrt ε * u) / ε)⁻¹
    rw [mul_comm u r, hden]
    dsimp [r]
    field_simp
  calc
    r * ∫ t in Set.Icc (0 : ℝ) δ, g t ∂volume =
        ∫ u in (0 : ℝ)..B, ε * g (u * r) ∂volume := hscale
    _ = ∫ u in Set.Ioc 0 B, profileLongitudinalCore f ε u ∂volume := by
      rw [intervalIntegral.integral_of_le hB.le]
      exact integral_congr_ae (ae_of_all _ hcore)
    _ = ∫ u, profileLongitudinalKernel f δ ε u ∂volume := by
      change (∫ u in Set.Ioc 0 B, profileLongitudinalCore f ε u ∂volume) =
        ∫ u, (Set.Ioc 0 B).indicator (profileLongitudinalCore f ε) u ∂volume
      exact (integral_indicator measurableSet_Ioc).symm

private lemma profileLongitudinalCore_tendsto_zero (f : ℝ → ℝ) (u : ℝ)
    (hu : 0 < u)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop) :
    Tendsto (fun ε : ℝ => profileLongitudinalCore f ε u) (𝓝[>] 0) (𝓝 0) := by
  let F : Filter ℝ := 𝓝[>] 0
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε) F (𝓝 0) := by
    have hcont : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
    simpa [F] using hcont.mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun ε : ℝ => Real.sqrt ε * u) F (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using hsqrt.mul_const u
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos (Real.sqrt_pos.mpr hε) hu
  have hratioT : Tendsto
      (fun ε : ℝ => f (Real.sqrt ε * u) / (Real.sqrt ε * u) ^ 2 * u ^ 2) F atTop := by
    exact (hsharp.comp hmap).atTop_mul_const (sq_pos_of_pos hu)
  have hratioEq :
      (fun ε => f (Real.sqrt ε * u) / (Real.sqrt ε * u) ^ 2 * u ^ 2) =ᶠ[F]
        fun ε => f (Real.sqrt ε * u) / ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hrpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
    have hden : (Real.sqrt ε * u) ^ 2 = ε * u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hεpos)]
    rw [hden]
    field_simp
  have hratioT' : Tendsto (fun ε : ℝ => f (Real.sqrt ε * u) / ε) F atTop :=
    hratioT.congr' hratioEq
  have hplusT : Tendsto (fun ε : ℝ => 1 + f (Real.sqrt ε * u) / ε) F atTop :=
    tendsto_const_nhds.add_atTop hratioT'
  have hinvT : Tendsto
      (fun ε : ℝ => (1 + f (Real.sqrt ε * u) / ε)⁻¹) F (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hplusT
  simpa [profileLongitudinalCore, F] using hinvT

private lemma profileLongitudinalTailMonotone (f : ℝ → ℝ) (r δ : ℝ)
    (hr : 0 < r) (_hδ : r ≤ δ) (hconvex : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    (hfr : 0 < f r) : ∀ t ∈ Set.Icc r δ, f r ≤ f t := by
  intro t ht
  by_cases htr : t = r
  · simp [htr]
  have hrt : r < t := lt_of_le_of_ne ht.1 (Ne.symm htr)
  have htpos : 0 < t := lt_trans hr hrt
  have hsecant := hconvex.secant_mono (a := 0) (x := r) (y := t)
    (Set.mem_univ 0) (Set.mem_univ r) (Set.mem_univ t)
    (ne_of_gt hr) (ne_of_gt htpos) hrt.le
  have hratio : f r / r ≤ f t / t := by simpa [hzero] using hsecant
  have hcross : f r * t ≤ f t * r := (div_le_div_iff₀ hr htpos).mp hratio
  nlinarith [hcross, hfr.le, ht.1]

private lemma profileLongitudinalCore_bound (f : ℝ → ℝ) (δ r ε u C : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) (hsmall : Real.sqrt ε < r)
    (hC : 1 + 2 * δ ^ 2 / f r ≤ C) (hfr : 0 < f r)
    (hnear : ∀ t ∈ Set.Icc (0 : ℝ) r, t ^ 2 ≤ f t)
    (htail : ∀ t ∈ Set.Icc r δ, f r ≤ f t)
    (hu : u ∈ Set.Ioc 0 (δ / Real.sqrt ε)) :
    profileLongitudinalKernel f δ ε u ≤ C * (1 + u ^ 2)⁻¹ := by
  have hrε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hu0 : 0 < u := hu.1
  have huδ : u ≤ δ / Real.sqrt ε := hu.2
  have ht : 0 < Real.sqrt ε * u := mul_pos hrε hu0
  have htδ : Real.sqrt ε * u ≤ δ := by
    simpa [mul_comm] using (le_div_iff₀ hrε).mp huδ
  have hscale : (Real.sqrt ε * u) ^ 2 = ε * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hε)]
  have hbound : profileLongitudinalCore f ε u ≤ C * (1 + u ^ 2)⁻¹ := by
    by_cases hnear' : Real.sqrt ε * u ≤ r
    · have hquad := hnear _ ⟨le_of_lt ht, hnear'⟩
      have hratio : u ^ 2 ≤ f (Real.sqrt ε * u) / ε := by
        apply (le_div_iff₀ hε).2
        have hquad' : ε * u ^ 2 ≤ f (Real.sqrt ε * u) := by
          rw [← hscale]
          exact hquad
        simpa [mul_comm] using hquad'
      have hden : 1 + u ^ 2 ≤ 1 + f (Real.sqrt ε * u) / ε := by linarith
      have hdenpos : 0 < 1 + u ^ 2 := by positivity
      have hcore : profileLongitudinalCore f ε u ≤ (1 + u ^ 2)⁻¹ := by
        dsimp [profileLongitudinalCore]
        simpa only [one_div] using one_div_le_one_div_of_le hdenpos hden
      have hCpos : 1 ≤ C := by
        have hratioNonneg : 0 ≤ 2 * δ ^ 2 / f r := by positivity
        linarith [hC]
      have hbaseNonneg : 0 ≤ (1 + u ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
      calc
        profileLongitudinalCore f ε u ≤ (1 + u ^ 2)⁻¹ := hcore
        _ ≤ C * (1 + u ^ 2)⁻¹ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hCpos hbaseNonneg
    · have htail' : r ≤ Real.sqrt ε * u := le_of_not_ge hnear'
      have htmem : Real.sqrt ε * u ∈ Set.Icc r δ := ⟨htail', htδ⟩
      have hfbound : f r ≤ f (Real.sqrt ε * u) := htail _ htmem
      have huLarge : 1 < u := by
        have hratio : 1 < r / Real.sqrt ε := (one_lt_div hrε).2 hsmall
        have hru : r / Real.sqrt ε ≤ u := by
          apply (div_le_iff₀ hrε).2
          simpa [mul_comm] using htail'
        exact hratio.trans_le hru
      have huSq : 1 ≤ u ^ 2 := by nlinarith
      have hδsq : ε * u ^ 2 ≤ δ ^ 2 := by
        rw [← hscale]
        nlinarith [sq_nonneg (δ - Real.sqrt ε * u)]
      have hcore : profileLongitudinalCore f ε u ≤ ε / f r := by
        dsimp [profileLongitudinalCore]
        have hden : 1 + f (Real.sqrt ε * u) / ε ≥ f r / ε := by
          have := div_le_div_of_nonneg_right hfbound (le_of_lt hε)
          linarith
        have hpos₁ : 0 < f r / ε := div_pos hfr hε
        have hinv := one_div_le_one_div_of_le hpos₁ hden
        calc
          (1 + f (Real.sqrt ε * u) / ε)⁻¹ ≤ (f r / ε)⁻¹ := by
            simpa only [one_div] using hinv
          _ = ε / f r := by field_simp
      have htailFinal : ε / f r ≤ C * (1 + u ^ 2)⁻¹ := by
        have hposden : 0 < 1 + u ^ 2 := by positivity
        have hprod : ε * (1 + u ^ 2) ≤ 2 * δ ^ 2 := by nlinarith [hδsq, huSq]
        have hdiv : ε / f r ≤ (2 * δ ^ 2) / (f r * (1 + u ^ 2)) := by
          apply (div_le_div_iff₀ hfr (mul_pos hfr hposden)).2
          nlinarith [mul_le_mul_of_nonneg_right hprod hfr.le]
        have heq : (2 * δ ^ 2) / (f r * (1 + u ^ 2)) =
            (2 * δ ^ 2 / f r) * (1 + u ^ 2)⁻¹ := by field_simp
        have hcoeff : 2 * δ ^ 2 / f r ≤ C := by
          have hnonneg : 0 ≤ (1 : ℝ) := by norm_num
          linarith [hC, hnonneg]
        calc
          ε / f r ≤ (2 * δ ^ 2) / (f r * (1 + u ^ 2)) := hdiv
          _ = (2 * δ ^ 2 / f r) * (1 + u ^ 2)⁻¹ := heq
          _ ≤ C * (1 + u ^ 2)⁻¹ := by
            have hbaseNonneg : 0 ≤ (1 + u ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
            exact mul_le_mul_of_nonneg_right hcoeff hbaseNonneg
      exact hcore.trans htailFinal
  simpa [profileLongitudinalKernel, hu] using hbound

/-- Proves the longitudinal thermal step in the proof of Lemma (sh:lem:profile), using the
fixed-endpoint split. -/
theorem profileLongitudinalThermal (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {a₀ δ : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδa₀ : δ < a₀) :
    Tendsto
      (fun ε : ℝ => Real.sqrt ε * ∫ t in Set.Icc (0 : ℝ) δ, (ε + f t)⁻¹ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  have _sourceRadius : 0 < a₀ := ha₀
  have _sourceEndpoint : δ < a₀ := hδa₀
  have hfcont : Continuous f := by
    apply continuousOn_univ.mp
    exact hconvex.continuousOn isOpen_univ
  have hev : {t : ℝ | 1 < f t / t ^ 2} ∈ 𝓝[>] (0 : ℝ) :=
    hsharp.eventually_gt_atTop 1
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hV
  let r : ℝ := min (η / 2) (δ / 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := by dsimp [r]; exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hnear : ∀ t ∈ Set.Icc (0 : ℝ) r, t ^ 2 ≤ f t := by
    intro t ht
    by_cases ht0 : t = 0
    · simp [ht0, hzero]
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have htη : t < η := by
      have htle : t ≤ r := ht.2
      have hrη : r ≤ η / 2 := min_le_left _ _
      have hηpos : 0 < η := hη
      nlinarith
    have htball : t ∈ Metric.ball (0 : ℝ) η := by
      simpa [Real.dist_eq, abs_of_pos htpos] using htη
    have hratio : 1 < f t / t ^ 2 := hVsub ⟨hball htball, htpos⟩
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
    have hquad : t ^ 2 < f t := by
      simpa using (lt_div_iff₀ ht2).mp hratio
    exact hquad.le
  have hfr : 0 < f r := by
    have hrr := hnear r ⟨le_of_lt hr, le_rfl⟩
    have : 0 < r ^ 2 := sq_pos_of_pos hr
    linarith
  have htail := profileLongitudinalTailMonotone f r δ hr hrδ.le hconvex hzero hfr
  let C : ℝ := 1 + 2 * δ ^ 2 / f r
  have hC : 1 + 2 * δ ^ 2 / f r ≤ C := le_rfl
  have hCpos : 0 < C := by dsimp [C]; positivity
  let F : Filter ℝ := 𝓝[>] 0
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε) F (𝓝 0) := by
    have hcont : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
    simpa [F] using hcont.mono_left nhdsWithin_le_nhds
  have hDCT : Tendsto
      (fun ε : ℝ => ∫ u, profileLongitudinalKernel f δ ε u ∂volume) F
        (𝓝 (∫ _u : ℝ, (0 : ℝ) ∂volume)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (f := fun _ : ℝ => (0 : ℝ))
      (bound := fun u => C * (1 + u ^ 2)⁻¹)
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hcoreMeas : Measurable (profileLongitudinalCore f ε) := by
        change Measurable (fun u => (1 + f (Real.sqrt ε * u) / ε)⁻¹)
        have hcomp : Measurable (fun u : ℝ => f (Real.sqrt ε * u)) :=
          hfcont.measurable.comp (measurable_const.mul measurable_id)
        have hratio : Measurable (fun u : ℝ => f (Real.sqrt ε * u) / ε) :=
          hcomp.div_const ε
        exact (measurable_const.add hratio).inv
      exact (hcoreMeas.indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [hsqrt.eventually (Iio_mem_nhds hr), self_mem_nhdsWithin]
        with ε hεsmall hε
      filter_upwards with u
      by_cases hu : u ∈ Set.Ioc 0 (δ / Real.sqrt ε)
      · have hkernelNonneg : 0 ≤ profileLongitudinalKernel f δ ε u := by
          simp only [profileLongitudinalKernel, Set.indicator_of_mem hu]
          dsimp [profileLongitudinalCore]
          have hquot : 0 ≤ f (Real.sqrt ε * u) / ε :=
            div_nonneg (hnonneg _) (le_of_lt hε)
          positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hkernelNonneg]
        exact profileLongitudinalCore_bound f δ r ε u C hδ hε hεsmall hC hfr
          hnear htail hu
      · simp only [profileLongitudinalKernel, Set.indicator_apply, ite_eq_right hu, norm_zero]
        have hbaseNonneg : 0 ≤ (1 + u ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
        exact mul_nonneg (le_of_lt hCpos) hbaseNonneg
    · have hbase : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume :=
        integrable_inv_one_add_sq
      exact hbase.const_mul C
    · filter_upwards with u
      by_cases hu : 0 < u
      · have hcorelim := profileLongitudinalCore_tendsto_zero f u hu hsharp
        have hsmall : ∀ᶠ ε in F, Real.sqrt ε < δ / u :=
          hsqrt.eventually (Iio_mem_nhds (div_pos hδ hu))
        have hinside : ∀ᶠ ε in F, u ∈ Set.Ioc 0 (δ / Real.sqrt ε) := by
          filter_upwards [hsmall, self_mem_nhdsWithin] with ε hsmall hε
          have hrpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
          have hprod : Real.sqrt ε * u < δ := (lt_div_iff₀ hu).mp hsmall
          have huB : u < δ / Real.sqrt ε := by
            apply (lt_div_iff₀ hrpos).2
            simpa [mul_comm] using hprod
          exact ⟨hu, huB.le⟩
        have heq : (fun ε => profileLongitudinalKernel f δ ε u) =ᶠ[F]
            fun ε => profileLongitudinalCore f ε u := by
          filter_upwards [hinside] with ε hε
          simp [profileLongitudinalKernel, hε]
        exact Filter.Tendsto.congr' heq.symm hcorelim
      · have hnot : ∀ ε, u ∉ Set.Ioc (0 : ℝ) (δ / Real.sqrt ε) := by
          intro ε
          simp only [Set.mem_Ioc]
          exact fun h => hu h.1
        have heq : (fun ε => profileLongitudinalKernel f δ ε u) =ᶠ[F]
            fun _ => 0 := by
          filter_upwards with ε
          simp [profileLongitudinalKernel, hnot ε]
        exact Filter.Tendsto.congr' heq.symm
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) F (𝓝 0))
  have hDCT0 : Tendsto
      (fun ε : ℝ => ∫ u, profileLongitudinalKernel f δ ε u ∂volume) F (𝓝 0) := by
    simpa using hDCT
  have hmain : Tendsto
      (fun ε : ℝ => Real.sqrt ε * ∫ t in Set.Icc (0 : ℝ) δ,
        (ε + f t)⁻¹ ∂volume) F (𝓝 0) :=
    hDCT0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (profileLongitudinalRescale f δ ε hδ hε).symm)
  simpa [F] using hmain

end GKEK.Internal.Cusp

end
