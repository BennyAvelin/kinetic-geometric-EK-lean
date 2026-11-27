/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.ShLemProfilePositiveIncreasing

/-!
# Longitudinal thermal diffusion estimate

The diffusion integral step in the proof of Lemma (sh:lem:profile), with. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace GKEK.Internal.Cusp

private lemma profileDiffusionPositive (f : ℝ → ℝ) (a₀ : ℝ)
    (ha₀ : 0 < a₀) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop) :
    ∀ t ∈ Ioo 0 a₀, 0 < f t := by
  have hpositiveEventually : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
    filter_upwards [hsharp.eventually_gt_atTop 0, self_mem_nhdsWithin] with t hratio ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hratio' : 0 < f t / t ^ 2 := by simpa using hratio
    exact (div_pos_iff_of_pos_right ht2).mp hratio'
  intro t ht
  have hnebot : NeBot (𝓝[Ioo 0 a₀] (0 : ℝ)) := left_nhdsWithin_Ioo_neBot ha₀
  have hnear : ∀ᶠ s in 𝓝[Ioo 0 a₀] (0 : ℝ), 0 < f s :=
    hpositiveEventually.filter_mono (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  have hlessNhds : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s < t := Iio_mem_nhds ht.1
  have hless : ∀ᶠ s in 𝓝[Ioo 0 a₀] (0 : ℝ), s < t :=
    hlessNhds.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in 𝓝[Ioo 0 a₀] (0 : ℝ), s ∈ Ioo 0 a₀ := self_mem_nhdsWithin
  have hcombined : ∀ᶠ s in 𝓝[Ioo 0 a₀] (0 : ℝ),
      0 < f s ∧ s < t ∧ s ∈ Ioo 0 a₀ := by
    filter_upwards [hnear, hless, hmem] with s hs hst hsIoo
    exact ⟨hs, hst, hsIoo⟩
  obtain ⟨s, hs⟩ := @Filter.Eventually.exists ℝ
    (fun s => 0 < f s ∧ s < t ∧ s ∈ Ioo 0 a₀) (𝓝[Ioo 0 a₀] (0 : ℝ)) hnebot hcombined
  have hsecant := hconvex.secant_mono (a := 0) (x := s) (y := t)
    (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t) (ne_of_gt hs.2.2.1)
    (ne_of_gt ht.1) hs.2.1.le
  have hsecant' : f s / s ≤ f t / t := by simpa [hzero] using hsecant
  have hratio : 0 < f s / s := div_pos hs.1 hs.2.2.1
  have hratio' : 0 < f t / t := hratio.trans_le hsecant'
  have hftne : f t ≠ 0 := by
    intro hft
    rw [hft] at hratio'
    simp at hratio'
  exact lt_of_le_of_ne (hnonneg t) (Ne.symm hftne)

private lemma profileDiffusionKernelAntitone (x y : ℝ) (hxp : 0 < x) (hxy : x ≤ y) :
    y ^ (-(3 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) := by
  have hyp : 0 < y := lt_of_lt_of_le hxp hxy
  have hpow : x ^ (3 / 2 : ℝ) ≤ y ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hxp.le hxy (by norm_num)
  have hy : y ^ (-(3 / 2 : ℝ)) = (y ^ (3 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg hyp.le (3 / 2 : ℝ)
  have hx : x ^ (-(3 / 2 : ℝ)) = (x ^ (3 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg hxp.le (3 / 2 : ℝ)
  rw [hy, hx]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hyp _) (Real.rpow_pos_of_pos hxp _)).2 hpow

private lemma profileDiffusionQuadraticBound (ε L r : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 ≤ r) :
    ε * ∫ t in Icc (0 : ℝ) r, Real.rpow (ε + L * t ^ 2) (-(3 / 2 : ℝ)) ∂volume ≤
      1 / Real.sqrt L := by
  have hzpos (x : ℝ) : 0 < ε + L * x ^ 2 := by positivity
  let F : ℝ → ℝ := fun x => x * (ε + L * x ^ 2) ^ (-(1 / 2 : ℝ))
  have hpow (x : ℝ) :
      (ε + L * x ^ 2) ^ (-(1 / 2 : ℝ)) =
        (ε + L * x ^ 2) * (ε + L * x ^ 2) ^ (-(3 / 2 : ℝ)) := by
    calc
      (ε + L * x ^ 2) ^ (-(1 / 2 : ℝ)) =
          (ε + L * x ^ 2) ^ ((1 : ℝ) + (-(3 / 2 : ℝ))) := by norm_num
      _ = (ε + L * x ^ 2) ^ (1 : ℝ) *
          (ε + L * x ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_add (hzpos x) _ _
      _ = (ε + L * x ^ 2) * (ε + L * x ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
  have hderiv (x : ℝ) : HasDerivAt F
      (ε * (ε + L * x ^ 2) ^ (-(3 / 2 : ℝ))) x := by
    have hbase : HasDerivAt (fun y : ℝ => ε + L * y ^ 2) (2 * L * x) x := by
      convert (hasDerivAt_const x ε).add
        ((hasDerivAt_const x L).mul ((hasDerivAt_id x).pow 2)) using 1
      · funext y
        simp
      · simp
        ring
    have hpow' : HasDerivAt (fun y : ℝ => (ε + L * y ^ 2) ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * (ε + L * x ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * L * x)) x := by
      convert (Real.hasDerivAt_rpow_const (x := ε + L * x ^ 2)
        (p := -(1 / 2 : ℝ)) (Or.inl (ne_of_gt (hzpos x)))).comp x hbase using 1
      · funext y
        rfl
      · norm_num
    have h := (hasDerivAt_id x).mul hpow'
    convert h using 1
    · funext y
      rfl
    · simp only [id_eq]
      rw [hpow x]
      ring
  have hcont : Continuous fun x : ℝ => ε * (ε + L * x ^ 2) ^ (-(3 / 2 : ℝ)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hbase : ContinuousAt (fun y : ℝ => ε + L * y ^ 2) x := by fun_prop
    exact continuousAt_const.mul (hbase.rpow_const (Or.inl (ne_of_gt (hzpos x))))
  have hEval : (∫ t in (0 : ℝ)..r,
      ε * Real.rpow (ε + L * t ^ 2) (-(3 / 2 : ℝ)) ∂volume) = F r - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hderiv x) (hcont.intervalIntegrable 0 r)
  have hEq : ε * ∫ t in Icc (0 : ℝ) r,
      Real.rpow (ε + L * t ^ 2) (-(3 / 2 : ℝ)) ∂volume =
        ∫ t in (0 : ℝ)..r, ε * Real.rpow (ε + L * t ^ 2) (-(3 / 2 : ℝ)) ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
      ← intervalIntegral.integral_const_mul ε]
  have hroot : Real.sqrt (L * r ^ 2) ≤ Real.sqrt (ε + L * r ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  have hrootEq : Real.sqrt (L * r ^ 2) = Real.sqrt L * r := by
    rw [Real.sqrt_mul (le_of_lt hL), Real.sqrt_sq_eq_abs, abs_of_nonneg hr]
  have hendpoint : F r ≤ 1 / Real.sqrt L := by
    have hden : 0 < Real.sqrt (ε + L * r ^ 2) := Real.sqrt_pos.mpr (hzpos r)
    have hLroot : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    have hdiv : r / Real.sqrt (ε + L * r ^ 2) ≤ 1 / Real.sqrt L := by
      rw [div_le_div_iff₀ hden hLroot]
      calc
        r * Real.sqrt L = Real.sqrt (L * r ^ 2) := by rw [hrootEq]; ring
        _ ≤ Real.sqrt (ε + L * r ^ 2) := hroot
        _ = 1 * Real.sqrt (ε + L * r ^ 2) := by ring
    have hF : F r = r / Real.sqrt (ε + L * r ^ 2) := by
      simp [F, Real.rpow_neg (hzpos r).le, Real.sqrt_eq_rpow, div_eq_mul_inv]
    rw [hF]
    exact hdiv
  rw [hEq, hEval]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0]
  simpa using hendpoint

private lemma profileDiffusionExpr_eq_interval (f : ℝ → ℝ) (ε δ : ℝ) (hδ : 0 ≤ δ) :
    ε * ∫ t in Icc (0 : ℝ) δ, Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume =
      ∫ t in (0 : ℝ)..δ, ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ,
    ← intervalIntegral.integral_const_mul ε]

/-- The diffusion integral step in the proof of Lemma (sh:lem:profile): for every fixed endpoint
below `a₀`, the rescaled diffusion integral tends to zero as `ε` decreases to zero. -/
theorem profileDiffusionIntegral (f : ℝ → ℝ) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {a₀ δ : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδa₀ : δ < a₀) :
    Tendsto (fun ε : ℝ => ε * ∫ t in Icc (0 : ℝ) δ,
      Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume) (𝓝[>] 0) (𝓝 0) := by
  have hfcont : Continuous f := by
    exact continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hconvex)
  have hfpos := profileDiffusionPositive f a₀ ha₀ hconvex hnonneg hzero hsharp
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hval : ε * ∫ t in Icc (0 : ℝ) δ,
        Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume =
          ∫ t in (0 : ℝ)..δ, ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume :=
      profileDiffusionExpr_eq_interval f ε δ hδ.le
    have hnonnegInt : 0 ≤ ∫ t in (0 : ℝ)..δ,
        ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume := by
      apply intervalIntegral.integral_nonneg hδ.le
      intro t ht
      have hbase : 0 < ε + f t := by linarith [hnonneg t]
      exact mul_nonneg hεpos.le (Real.rpow_nonneg hbase.le _)
    rw [hval]
    linarith
  · intro b hb
    let L : ℝ := (4 / b) ^ 2
    have hL : 0 < L := by dsimp [L]; positivity
    have hLroot : Real.sqrt L = 4 / b := by
      dsimp [L]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos (div_pos (by norm_num) hb)]
    have hquadsmall : 1 / Real.sqrt L < b / 2 := by
      rw [hLroot]
      field_simp
      linarith
    have hratioEventually : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), L ≤ f t / t ^ 2 :=
      hsharp.eventually_ge_atTop L
    have hratioNhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ∈ Ioi 0 → L ≤ f t / t ^ 2 :=
      eventually_nhdsWithin_iff.mp hratioEventually
    obtain ⟨r₀, hr₀, hnear⟩ := Metric.eventually_nhds_iff.mp hratioNhds
    let r : ℝ := min r₀ δ
    have hrpos : 0 < r := by dsimp [r]; exact lt_min hr₀ hδ
    have hrδ : r ≤ δ := min_le_right _ _
    have hrlt : r < a₀ := lt_of_le_of_lt hrδ hδa₀
    have hfr : 0 < f r := hfpos r ⟨hrpos, hrlt⟩
    have hquad : ∀ t ∈ Ioo 0 r, L * t ^ 2 ≤ f t := by
      intro t ht
      have hdist : dist t 0 < r₀ := by
        have ht' : t < r₀ := lt_of_lt_of_le ht.2 (min_le_left _ _)
        simpa [Real.dist_eq, abs_of_pos ht.1] using ht'
      have hratio := hnear hdist ht.1
      exact (le_div_iff₀ (sq_pos_of_pos ht.1)).mp hratio
    have hmono : ∀ t ∈ Ioo r δ, f r ≤ f t := by
      intro t ht
      have htpos : 0 < t := lt_trans hrpos ht.1
      have htlt : t < a₀ := lt_trans ht.2 hδa₀
      have hft : 0 < f t := hfpos t ⟨htpos, htlt⟩
      have hsecant := hconvex.secant_mono (a := 0) (x := r) (y := t)
        (Set.mem_univ 0) (Set.mem_univ r) (Set.mem_univ t) (ne_of_gt hrpos)
        (ne_of_gt htpos) ht.1.le
      have hsecant' : f r / r ≤ f t / t := by simpa [hzero] using hsecant
      have hcross : f r * t ≤ f t * r := (div_le_div_iff₀ hrpos htpos).mp hsecant'
      have hscaled : f r * (t / r) ≤ f t := by
        calc
          f r * (t / r) = (f r * t) / r := by ring
          _ ≤ f t := (div_le_iff₀ hrpos).2 hcross
      have hfactor : 1 ≤ t / r := (one_le_div hrpos).2 ht.1.le
      exact (le_trans (le_mul_of_one_le_right (le_of_lt hfr) hfactor) hscaled)
    have hC : 0 < Real.rpow (f r) (-(3 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos hfr _
    let C : ℝ := Real.rpow (f r) (-(3 / 2 : ℝ))
    have hCpos : 0 < C := by exact hC
    have hεbound : 0 < b / (4 * δ * C) := by positivity
    have hεeventually : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < b / (4 * δ * C) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hεbound)] with ε hε
      exact hε
    filter_upwards [hεeventually, self_mem_nhdsWithin] with ε hεsmall hε
    have hεpos : 0 < ε := hε
    have hkernelCont : Continuous fun t : ℝ => Real.rpow (ε + f t) (-(3 / 2 : ℝ)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hbase : ContinuousAt (fun s : ℝ => ε + f s) t := by fun_prop
      have hbasepos : 0 < ε + f t := by linarith [hnonneg t]
      exact hbase.rpow_const (Or.inl (ne_of_gt hbasepos))
    have hsmallInt : IntervalIntegrable
        (fun t : ℝ => ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ))) volume 0 r :=
      (hkernelCont.const_mul ε).intervalIntegrable 0 r
    have hquadCont : Continuous fun t : ℝ =>
        Real.rpow (ε + L * t ^ 2) (-(3 / 2 : ℝ)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hbase : ContinuousAt (fun s : ℝ => ε + L * s ^ 2) t := by fun_prop
      have hbasepos : 0 < ε + L * t ^ 2 := by positivity
      exact hbase.rpow_const (Or.inl (ne_of_gt hbasepos))
    have hquadInt : IntervalIntegrable
        (fun t : ℝ => ε * Real.rpow (ε + L * t ^ 2) (-(3 / 2 : ℝ))) volume 0 r :=
      (hquadCont.const_mul ε).intervalIntegrable 0 r
    have hsmallCompare :
        ∫ t in (0 : ℝ)..r, ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume ≤
          ∫ t in (0 : ℝ)..r, ε * Real.rpow (ε + L * t ^ 2) (-(3 / 2 : ℝ)) ∂volume := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hrpos.le hsmallInt hquadInt
      intro t ht
      have hbase : ε + L * t ^ 2 ≤ ε + f t := by nlinarith [hquad t ht]
      have hk := profileDiffusionKernelAntitone (ε + L * t ^ 2) (ε + f t)
        (by positivity) hbase
      exact mul_le_mul_of_nonneg_left hk hε.le
    have hquadratic := profileDiffusionQuadraticBound ε L r hε hL hrpos.le
    have hsmallBound :
        ∫ t in (0 : ℝ)..r, ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume ≤
          1 / Real.sqrt L := by
      calc
        _ ≤ ∫ t in (0 : ℝ)..r,
            ε * Real.rpow (ε + L * t ^ 2) (-(3 / 2 : ℝ)) ∂volume := hsmallCompare
        _ = ε * ∫ t in Icc (0 : ℝ) r,
            Real.rpow (ε + L * t ^ 2) (-(3 / 2 : ℝ)) ∂volume := by
              rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrpos.le,
                ← intervalIntegral.integral_const_mul ε]
        _ ≤ 1 / Real.sqrt L := hquadratic
    have hawayInt : IntervalIntegrable
        (fun t : ℝ => ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ))) volume r δ :=
      (hkernelCont.const_mul ε).intervalIntegrable r δ
    have hawayConst : IntervalIntegrable (fun _ : ℝ => ε * C) volume r δ :=
      continuous_const.intervalIntegrable r δ
    have hawayCompare :
        ∫ t in r..δ, ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume ≤
          ∫ t in r..δ, ε * C ∂volume := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hrδ hawayInt hawayConst
      intro t ht
      have hbase : f r ≤ ε + f t := by linarith [hmono t ht, hεpos]
      have hk := profileDiffusionKernelAntitone (f r) (ε + f t)
        (by positivity) hbase
      have hk' : Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ≤ C := by
        simpa [C] using hk
      exact mul_le_mul_of_nonneg_left hk' hε.le
    have hawayBound : ∫ t in r..δ, ε * C ∂volume ≤ ε * δ * C := by
      rw [intervalIntegral.integral_const]
      dsimp
      nlinarith [mul_nonneg hε.le hCpos.le, hrδ]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hsmallInt hawayInt
    have htotal :
        ∫ t in (0 : ℝ)..δ, ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume ≤
          1 / Real.sqrt L + ε * δ * C := by
      rw [← hsplit]
      linarith [hsmallBound, hawayCompare, hawayBound]
    have hval := profileDiffusionExpr_eq_interval f ε δ hδ.le
    rw [hval]
    have hεaway : ε * δ * C < b / 4 := by
      have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * δ * C)).mp hεsmall
      nlinarith
    linarith [htotal]

end GKEK.Internal.Cusp

end
