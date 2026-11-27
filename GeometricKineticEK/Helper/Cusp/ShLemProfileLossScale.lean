/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.ShLemProfilePositiveIncreasing

/-!
# Scale of the integrated longitudinal loss

The loss scale step in the proof of Lemma (sh:lem:profile). -/

@[expose] public section

open Filter Set Topology MeasureTheory

namespace GKEK.Internal.Cusp

private lemma profileLossAction_interval (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    cuspProfileAction f δ = ∫ t in (0 : ℝ)..δ, Real.sqrt (f t) := by
  rw [cuspProfileAction, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hδ]

private lemma profileLossSharpRadius (f : ℝ → ℝ)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop) (L : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t, 0 < t → t < η → L < f t / t ^ 2 := by
  have hev : {t : ℝ | L < f t / t ^ 2} ∈ 𝓝[>] (0 : ℝ) :=
    hsharp.eventually_gt_atTop L
  obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨η, hη, ?_⟩
  intro t ht hlt
  have htball : t ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by simpa using hlt⟩
  exact hsub ⟨hball htball, ht⟩

private lemma profileLossAction_le_endpoint (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    cuspProfileAction f δ ≤ δ * Real.sqrt (f δ) := by
  have hfcont : Continuous f :=
    continuousOn_univ.mp (hconvex.continuousOn isOpen_univ)
  have hsqrtcont : Continuous (fun t => Real.sqrt (f t)) := Real.continuous_sqrt.comp hfcont
  have hpoint : ∀ t ∈ Icc (0 : ℝ) δ, Real.sqrt (f t) ≤ Real.sqrt (f δ) := by
    intro t ht
    have ha : 0 ≤ t / δ := div_nonneg ht.1 hδ.le
    have hb : 0 ≤ 1 - t / δ := by
      rw [sub_nonneg]
      exact (div_le_one hδ).2 ht.2
    have hab : t / δ + (1 - t / δ) = 1 := by ring
    have hcomb := hconvex.2 (Set.mem_univ δ) (Set.mem_univ 0) ha hb hab
    have htcomb : (t / δ) * δ + (1 - t / δ) * 0 = t := by
      field_simp [ne_of_gt hδ]
      ring
    have hft : f t ≤ (t / δ) * f δ := by
      calc
        f t = f ((t / δ) * δ + (1 - t / δ) * 0) := by rw [htcomb]
        _ ≤ (t / δ) * f δ + (1 - t / δ) * f 0 := hcomb
        _ = (t / δ) * f δ := by simp [hzero]
    have hratio : t / δ ≤ 1 := (div_le_one hδ).2 ht.2
    have hft' : f t ≤ f δ := by
      calc
        f t ≤ (t / δ) * f δ := hft
        _ ≤ f δ := by
          nlinarith [mul_nonneg (hnonneg δ) (sub_nonneg.mpr hratio)]
    exact Real.sqrt_le_sqrt hft'
  rw [profileLossAction_interval f hδ.le]
  calc
    (∫ t in (0 : ℝ)..δ, Real.sqrt (f t)) ≤ ∫ t in (0 : ℝ)..δ, Real.sqrt (f δ) :=
      intervalIntegral.integral_mono_on hδ.le (hsqrtcont.intervalIntegrable 0 δ)
        (continuous_const.intervalIntegrable 0 δ) hpoint
    _ = δ * Real.sqrt (f δ) := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]

/-- The loss scale step in the proof of Lemma (sh:lem:profile): the integrated square-root action is
superquadratic and is negligible relative to the one-sided profile at the endpoint. -/
theorem profileLossScale (f : ℝ → ℝ) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop) :
    Tendsto (fun δ : ℝ => cuspProfileAction f δ / δ ^ 2) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ : ℝ => cuspProfileAction f δ / f δ) (𝓝[>] 0) (𝓝 0) := by
  have hfcont : Continuous f :=
    continuousOn_univ.mp (hconvex.continuousOn isOpen_univ)
  have hsqrtcont : Continuous (fun t => Real.sqrt (f t)) := Real.continuous_sqrt.comp hfcont
  have haction_nonneg : ∀ {δ : ℝ}, 0 < δ → 0 ≤ cuspProfileAction f δ := by
    intro δ hδ
    rw [profileLossAction_interval f hδ.le]
    exact intervalIntegral.integral_nonneg hδ.le fun t _ => Real.sqrt_nonneg _
  have smallEventually (η : ℝ) (hη : 0 < η) : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < η := by
    have hsmallN : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < η := by
      filter_upwards [Iio_mem_nhds hη] with δ hδ
      exact hδ
    exact hsmallN.filter_mono nhdsWithin_le_nhds
  constructor
  · refine tendsto_atTop.2 ?_
    intro A
    let M : ℝ := max A 0
    let K : ℝ := 4 * M + 1
    let L : ℝ := K ^ 2
    have hM : A ≤ M := le_max_left A 0
    have hMnonneg : 0 ≤ M := le_max_right A 0
    have hK : 0 < K := by dsimp [K]; linarith
    have hroot : Real.sqrt L = K := by
      dsimp [L]
      rw [Real.sqrt_sq hK.le]
    have hcoeff : A < Real.sqrt L / 4 := by
      rw [hroot]
      dsimp [K]
      linarith
    obtain ⟨η, hη, hηsharp⟩ := profileLossSharpRadius f hsharp L
    filter_upwards [self_mem_nhdsWithin, smallEventually η hη] with δ hδ hδη
    have hδpos : 0 < δ := hδ
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδpos
    have hlower : Real.sqrt L * δ ^ 2 / 4 ≤ cuspProfileAction f δ := by
      rw [profileLossAction_interval f hδpos.le]
      have hfirstInt : IntervalIntegrable (fun t => Real.sqrt (f t)) volume 0 (δ / 2) :=
        hsqrtcont.intervalIntegrable 0 (δ / 2)
      have hsecondInt : IntervalIntegrable (fun t => Real.sqrt (f t)) volume (δ / 2) δ :=
        hsqrtcont.intervalIntegrable (δ / 2) δ
      have hconstantInt :
          IntervalIntegrable (fun _ : ℝ => Real.sqrt L * (δ / 2)) volume (δ / 2) δ :=
        continuous_const.intervalIntegrable (δ / 2) δ
      have hpoint : ∀ t ∈ Icc (δ / 2) δ,
          Real.sqrt L * (δ / 2) ≤ Real.sqrt (f t) := by
        intro t ht
        have hδhalf : 0 < δ / 2 := by positivity
        have htpos : 0 < t := lt_of_lt_of_le hδhalf ht.1
        have hsharp_t : L < f t / t ^ 2 := hηsharp t htpos (lt_of_le_of_lt ht.2 hδη)
        have hft : L * t ^ 2 ≤ f t := by
          exact le_of_lt ((lt_div_iff₀ (sq_pos_of_pos htpos)).mp hsharp_t)
        have hroot_t : Real.sqrt L * t ≤ Real.sqrt (f t) := by
          calc
            Real.sqrt L * t = Real.sqrt (L * t ^ 2) := by
              dsimp [L]
              rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le,
                Real.sqrt_sq htpos.le]
            _ ≤ Real.sqrt (f t) := Real.sqrt_le_sqrt hft
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (Real.sqrt_nonneg L)) hroot_t
      have hsecond := intervalIntegral.integral_mono_on (by linarith [hδpos])
        hconstantInt hsecondInt hpoint
      have hconst_eval :
          (∫ t in (δ / 2)..δ, Real.sqrt L * (δ / 2)) = Real.sqrt L * δ ^ 2 / 4 := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      have hfirst_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(δ / 2), Real.sqrt (f t) :=
        intervalIntegral.integral_nonneg (by linarith [hδpos]) fun t _ => Real.sqrt_nonneg _
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hfirstInt hsecondInt
      calc
        Real.sqrt L * δ ^ 2 / 4 ≤ ∫ t in (δ / 2)..δ, Real.sqrt (f t) := by
          rw [← hconst_eval]
          exact hsecond
        _ ≤ (∫ t in (0 : ℝ)..(δ / 2), Real.sqrt (f t)) +
              ∫ t in (δ / 2)..δ, Real.sqrt (f t) := le_add_of_nonneg_left hfirst_nonneg
        _ = ∫ t in (0 : ℝ)..δ, Real.sqrt (f t) := hsplit
    have hAcoeff : A ≤ Real.sqrt L / 4 := le_of_lt hcoeff
    apply (le_div_iff₀ hδsq).2
    nlinarith [hlower]
  · refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨η, hη, hηsharp⟩ := profileLossSharpRadius f hsharp 1
      filter_upwards [self_mem_nhdsWithin, smallEventually η hη] with δ hδ hδη
      have hδpos : 0 < δ := hδ
      have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδpos
      have hsharpδ := hηsharp δ hδpos hδη
      have hfδ : 0 < f δ := by
        have hmul := (lt_div_iff₀ hδsq).mp hsharpδ
        linarith
      have hnonneg : 0 ≤ cuspProfileAction f δ / f δ :=
        div_nonneg (haction_nonneg hδpos) (le_of_lt hfδ)
      exact lt_of_lt_of_le ha hnonneg
    · intro a ha
      let K : ℝ := (2 / a) ^ 2
      have hK : 0 < K := by
        dsimp [K]
        positivity
      have hrootK : Real.sqrt K = 2 / a := by
        dsimp [K]
        rw [Real.sqrt_sq]
        positivity
      obtain ⟨η, hη, hηsharp⟩ := profileLossSharpRadius f hsharp K
      filter_upwards [self_mem_nhdsWithin, smallEventually η hη] with δ hδ hδη
      have hδpos : 0 < δ := hδ
      have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδpos
      have hsharpδ := hηsharp δ hδpos hδη
      have hKδ : K * δ ^ 2 < f δ := (lt_div_iff₀ hδsq).mp hsharpδ
      have hfδ : 0 < f δ := by nlinarith
      have hsqrtδ : 0 < Real.sqrt (f δ) := Real.sqrt_pos.2 hfδ
      have hupper := profileLossAction_le_endpoint f hconvex hnonneg hzero hδpos
      have hquot : cuspProfileAction f δ / f δ ≤ δ / Real.sqrt (f δ) := by
        rw [div_le_div_iff₀ hfδ hsqrtδ]
        have hmul := mul_le_mul_of_nonneg_right hupper (le_of_lt hsqrtδ)
        calc
          cuspProfileAction f δ * Real.sqrt (f δ) ≤
              (δ * Real.sqrt (f δ)) * Real.sqrt (f δ) := hmul
          _ = δ * f δ := by
            calc
              (δ * Real.sqrt (f δ)) * Real.sqrt (f δ) =
                  δ * (Real.sqrt (f δ) ^ 2) := by ring
              _ = δ * f δ := by rw [Real.sq_sqrt (le_of_lt hfδ)]
      have hrootBound : Real.sqrt K * δ ≤ Real.sqrt (f δ) := by
        calc
          Real.sqrt K * δ = Real.sqrt (K * δ ^ 2) := by
            rw [Real.sqrt_mul hK.le, Real.sqrt_sq hδpos.le]
          _ ≤ Real.sqrt (f δ) := Real.sqrt_le_sqrt hKδ.le
      have hquot' : δ / Real.sqrt (f δ) ≤ 1 / Real.sqrt K := by
        rw [div_le_div_iff₀ hsqrtδ (Real.sqrt_pos.2 hK)]
        simpa [mul_comm] using hrootBound
      have hsmall : 1 / Real.sqrt K < a := by
        rw [hrootK]
        have hcancel : (1 : ℝ) / (2 / a) = a / 2 := by field_simp [ne_of_gt ha]
        rw [hcancel]
        linarith
      exact lt_of_le_of_lt (hquot.trans hquot') hsmall

end GKEK.Internal.Cusp

end
