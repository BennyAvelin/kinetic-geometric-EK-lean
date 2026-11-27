/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShLemProfile
public import GeometricKineticEK.Helper.Cusp.ShLemForceSplit

/-!
# General-force witnesses from linear bounds

The general force witnesses step in the proof of Corollary (sh:cor:linear), with. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Cusp

private lemma linearSideSharp {g : ℝ → ℝ} (hsharp : CuspSharpProfile g)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    Tendsto (fun t : ℝ => g (σ * t) / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop := by
  have hσcases : σ = -1 ∨ σ = 1 := by
    simpa using hσ
  have hσsq : σ ^ 2 = 1 := by
    rcases hσcases with h | h <;> simp [h]
  have hσne : σ ≠ 0 := by
    rcases hσcases with h | h <;> simp [h]
  have hmap : Tendsto (fun t : ℝ => σ * t) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hle : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 := nhdsWithin_le_nhds
      have hcont : Continuous (fun t : ℝ => σ * t) := by fun_prop
      simpa using hcont.continuousAt.tendsto.mono_left hle
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero hσne (ne_of_gt ht)
  have h := hsharp.comp hmap
  change Tendsto (fun t : ℝ => g (σ * t) / (σ * t) ^ 2)
    (nhdsWithin 0 (Ioi 0)) atTop at h
  have heq : (fun t : ℝ => g (σ * t) / (σ * t) ^ 2) =
      fun t => g (σ * t) / t ^ 2 := by
    funext t
    rw [mul_pow, hσsq]
    simp
  rw [heq] at h
  exact h

private noncomputable def linearControls {a₀ a₁ C : ℝ} (ha₁ : 0 < a₁) (ha₁a₀ : a₁ < a₀)
    (hC : 0 ≤ C) (f : ℝ → ℝ) : CuspForceControls a₀ f (cuspProfileAction f) := by
  refine {
    a₁ := a₁
    b := 1 / 2
    C_R := C
    F := fun t => C * t
    J := fun t => C * t
    k := fun t => t ^ 2
    a₁_pos := ha₁
    a₁_lt := ha₁a₀
    b_pos := by norm_num
    C_R_nonneg := hC
    F_measurable := by fun_prop
    J_measurable := by fun_prop
    F_nonneg := by
      intro t ht
      exact mul_nonneg hC ht.1
    J_nonneg := by
      intro t ht
      exact mul_nonneg hC ht.1
    F_locally_bounded := by
      intro K hKc hK
      refine ⟨C * a₁, ?_⟩
      intro t ht
      have htI := hK ht
      have htle : t ≤ a₁ := le_of_lt htI.2
      nlinarith [mul_nonneg hC (sub_nonneg.mpr htle)]
    J_locally_bounded := by
      intro K hKc hK
      refine ⟨C * a₁, ?_⟩
      intro t ht
      have htI := hK ht
      have htle : t ≤ a₁ := le_of_lt htI.2
      nlinarith [mul_nonneg hC (sub_nonneg.mpr htle)]
    k_monotone := by
      intro x hx y hy hxy
      dsimp
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.1 hy.1)]
    k_locally_lipschitz := by
      have hcont : ContDiffOn ℝ 1 (fun t : ℝ => t ^ 2) (Ico 0 a₁) :=
        (contDiff_id.pow 2).contDiffOn
      exact hcont.locallyLipschitzOn (convex_Ico 0 a₁)
    k_zero := by norm_num
    k_pos := by
      intro t ht
      exact sq_pos_of_pos ht.1
  }

private lemma linearSharpRadius {a₁ : ℝ} (ha₁ : 0 < a₁) (f : ℝ → ℝ)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop) :
    ∃ δ₁, 0 < δ₁ ∧ δ₁ < a₁ ∧ ∀ t ∈ Ioo 0 δ₁, t ^ 2 < f t := by
  have hnear : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t ^ 2 < f t := by
    filter_upwards [hsharp.eventually_gt_atTop 1, self_mem_nhdsWithin] with t hratio ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    exact (one_lt_div₀ ht2).mp hratio
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let δ₁ := min r a₁ / 2
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₁a₁ : δ₁ < a₁ := by
    dsimp [δ₁]
    have hmin : min r a₁ ≤ a₁ := min_le_right r a₁
    linarith
  refine ⟨δ₁, hδ₁, hδ₁a₁, ?_⟩
  intro t ht
  have htr : t < r := by
    have hmin : min r a₁ ≤ r := min_le_left r a₁
    have hminpos : 0 < min r a₁ := lt_min hr ha₁
    have hhalf : min r a₁ / 2 ≤ min r a₁ := by linarith
    calc
      t < min r a₁ / 2 := by simpa [δ₁] using ht.2
      _ ≤ min r a₁ := hhalf
      _ ≤ r := hmin
  have htball : t ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using htr
  exact hVsub ⟨hball htball, ht.1⟩

private lemma linearSqrtSquare {t : ℝ} (ht : 0 < t) :
    (t ^ 2) ^ (1 / 2 : ℝ) = t := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_pos ht]

private lemma linearFixedIntegrability {a₁ δ₁ C : ℝ} (hC : 0 ≤ C)
    (hδ₁a₁ : δ₁ ≤ a₁) (f : ℝ → ℝ) (hfmeas : Measurable f)
    (hquad : ∀ t ∈ Ioc 0 δ₁, t ^ 2 < f t)
    (hprofile : ∫⁻ t in Ioc 0 a₁,
      (ENNReal.ofReal (Real.sqrt (f t)))⁻¹ ∂volume < ⊤) :
    (∫⁻ t in Ioc 0 δ₁,
      ENNReal.ofReal ((2 * C * t) / f t) ∂volume < ⊤) ∧
    (∫⁻ t in Ioc 0 δ₁,
      ENNReal.ofReal (C ^ 2 / Real.sqrt (f t)) ∂volume < ⊤) := by
  let w : ℝ → ℝ≥0∞ := fun t => (ENNReal.ofReal (Real.sqrt (f t)))⁻¹
  have hwmeas : Measurable w := by fun_prop
  have hlongPoint : ∀ t ∈ Ioc 0 δ₁,
      ENNReal.ofReal ((2 * C * t) / f t) ≤ ENNReal.ofReal (2 * C) * w t := by
    intro t ht
    have hfpos : 0 < f t := lt_trans (sq_pos_of_pos ht.1) (hquad t ht)
    have hsqrtpos : 0 < Real.sqrt (f t) := Real.sqrt_pos.2 hfpos
    have htle : t ≤ Real.sqrt (f t) := Real.le_sqrt_of_sq_le (le_of_lt (hquad t ht))
    have hprod : t * Real.sqrt (f t) ≤ f t := by
      calc
        t * Real.sqrt (f t) ≤ Real.sqrt (f t) * Real.sqrt (f t) :=
          mul_le_mul_of_nonneg_right htle (Real.sqrt_nonneg _)
        _ = f t := by rw [← pow_two, Real.sq_sqrt (le_of_lt hfpos)]
    have hratio : (2 * C * t) / f t ≤ (2 * C) / Real.sqrt (f t) := by
      apply (div_le_div_iff₀ hfpos hsqrtpos).2
      calc
        (2 * C * t) * Real.sqrt (f t) = (2 * C) * (t * Real.sqrt (f t)) := by ring
        _ ≤ (2 * C) * f t := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (2 * C) * f t := rfl
    have hright : ENNReal.ofReal ((2 * C) / Real.sqrt (f t)) =
        ENNReal.ofReal (2 * C) * w t := by
      rw [ENNReal.ofReal_div_of_pos hsqrtpos, div_eq_mul_inv]
    rw [← hright]
    exact ENNReal.ofReal_le_ofReal hratio
  have htransPoint : ∀ t ∈ Ioc 0 δ₁,
      ENNReal.ofReal (C ^ 2 / Real.sqrt (f t)) = ENNReal.ofReal (C ^ 2) * w t := by
    intro t ht
    have hfpos : 0 < f t := lt_trans (sq_pos_of_pos ht.1) (hquad t ht)
    have hsqrtpos : 0 < Real.sqrt (f t) := Real.sqrt_pos.2 hfpos
    rw [ENNReal.ofReal_div_of_pos hsqrtpos, div_eq_mul_inv]
  have hsubset : Ioc 0 δ₁ ⊆ Ioc 0 a₁ := Ioc_subset_Ioc_right hδ₁a₁
  have hlongFin : ∫⁻ t in Ioc 0 δ₁, ENNReal.ofReal ((2 * C * t) / f t) ∂volume < ⊤ := by
    calc
      _ ≤ ∫⁻ t in Ioc 0 δ₁, ENNReal.ofReal (2 * C) * w t ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hlongPoint t ht
      _ ≤ ∫⁻ t in Ioc 0 a₁, ENNReal.ofReal (2 * C) * w t ∂volume :=
        lintegral_mono_set hsubset
      _ ≤ ENNReal.ofReal (2 * C) * ∫⁻ t in Ioc 0 a₁, w t ∂volume :=
        le_of_eq (lintegral_const_mul _ hwmeas)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) hprofile
  have htransFin : ∫⁻ t in Ioc 0 δ₁, ENNReal.ofReal (C ^ 2 / Real.sqrt (f t)) ∂volume < ⊤ := by
    calc
      _ ≤ ∫⁻ t in Ioc 0 δ₁, ENNReal.ofReal (C ^ 2) * w t ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (htransPoint t ht).le
      _ ≤ ∫⁻ t in Ioc 0 a₁, ENNReal.ofReal (C ^ 2) * w t ∂volume :=
        lintegral_mono_set hsubset
      _ ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ t in Ioc 0 a₁, w t ∂volume :=
        le_of_eq (lintegral_const_mul _ hwmeas)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) hprofile
  exact ⟨hlongFin, htransFin⟩

private lemma linearExitSmall {a₁ C : ℝ} (ha₁ : 0 < a₁)
    (f : ℝ → ℝ)
    (hscale : Tendsto (fun δ : ℝ => cuspProfileAction f δ / δ ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop) :
    ∀ η, 0 < η → ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ a₁ ∧ ∀ δ ∈ Ioo 0 δ₀,
      (δ ^ 2 + (∫ t in Ioc 0 δ, C * t ∂volume) +
        C * δ * (δ ^ 2) ^ (1 / 2 : ℝ)) / cuspProfileAction f δ < η := by
  have hDpos : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
      0 < cuspProfileAction f δ := by
    filter_upwards [hscale.eventually_gt_atTop 1, self_mem_nhdsWithin] with δ hratio hδ
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hratio' : 0 < cuspProfileAction f δ / δ ^ 2 := by linarith
    exact (div_pos_iff_of_pos_right hδ2).mp hratio'
  have hinv := tendsto_inv_atTop_zero.comp hscale
  have heqInv : (fun δ : ℝ => (cuspProfileAction f δ / δ ^ 2)⁻¹) =ᶠ[
      nhdsWithin 0 (Ioi 0)] fun δ => δ ^ 2 / cuspProfileAction f δ := by
    filter_upwards [hDpos, self_mem_nhdsWithin] with δ hD hδ
    field_simp [ne_of_gt hD, ne_of_gt hδ]
  have hratio : Tendsto (fun δ : ℝ => δ ^ 2 / cuspProfileAction f δ)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := hinv.congr' heqInv
  let K : ℝ := 1 + (3 / 2 : ℝ) * C
  have hratioK : Tendsto (fun δ : ℝ => K * (δ ^ 2 / cuspProfileAction f δ))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [K] using hratio.const_mul K
  intro η hη
  let E : ℝ → ℝ := fun δ =>
    (δ ^ 2 + (∫ t in Ioc 0 δ, C * t ∂volume) +
      C * δ * (δ ^ 2) ^ (1 / 2 : ℝ)) / cuspProfileAction f δ
  have hEeq : E =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun δ => K * (δ ^ 2 / cuspProfileAction f δ) := by
    filter_upwards [hDpos, self_mem_nhdsWithin] with δ hD hδ
    have hInt : ∫ t in Ioc 0 δ, C * t ∂volume = C * (δ ^ 2 / 2) := by
      rw [integral_const_mul]
      rw [← intervalIntegral.integral_of_le (le_of_lt hδ), integral_id]
      norm_num
    dsimp [E]
    rw [hInt, linearSqrtSquare hδ]
    field_simp [ne_of_gt hD]
    dsimp [K]
    ring
  have hE : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), E δ < η := by
    filter_upwards [hEeq, hratioK.eventually (Iio_mem_nhds hη)] with δ heq hlt
    rw [heq]
    exact hlt
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hE
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let δ₀ := min r a₁
  refine ⟨δ₀, lt_min hr ha₁, min_le_right r a₁, ?_⟩
  intro δ hδ
  have hδr : δ < r := lt_of_lt_of_le hδ.2 (min_le_left r a₁)
  have hδball : δ ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ.1] using hδr
  exact hVsub ⟨hball hδball, hδ.1⟩

private noncomputable def linearGeneralForceSide {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : CuspSharpProfile geo.unstable) (a₁ C : ℝ)
    (ha₁ : 0 < a₁) (ha₁a₀ : a₁ < geo.radius) (hC : 0 ≤ C)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hlinear : ∀ᵐ z ∂(volume.restrict (Ioo 0 a₁ ×ˢ geo.transverseDomain)),
      |deriv (fun t => cuspMixedRemainder geo.chart U geo.height geo.unstable
        geo.transverse (σ * t) z.2) z.1| ≤ C * (z.1 + Real.sqrt (geo.transverse z.2)) ∧
      ‖gradient (fun y => cuspMixedRemainder geo.chart U geo.height geo.unstable
        geo.transverse (σ * z.1) y) z.2‖ ≤ C * z.1)
    (hprofile : (∫⁻ t in Ioc 0 a₁,
        (ENNReal.ofReal (Real.sqrt (geo.unstable (σ * t))))⁻¹ ∂volume) < ⊤ ∧
      Tendsto (fun δ => geo.unstable (σ * δ) /
        cuspProfileAction (fun t => geo.unstable (σ * t)) δ *
          ∫ t in Ioc 0 δ, t / geo.unstable (σ * t) ∂volume)
        (nhdsWithin 0 (Ioo 0 a₁)) (nhds 0)) :
    CuspGeneralForceSide geo.radius σ geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y) := by
  let f : ℝ → ℝ := fun t => geo.unstable (σ * t)
  let Rtilde : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
    fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y
  have hconvex : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    change geo.unstable (σ * (a * x + b * y)) ≤
      a * geo.unstable (σ * x) + b * geo.unstable (σ * y)
    calc
      geo.unstable (σ * (a * x + b * y)) =
          geo.unstable (a * (σ * x) + b * (σ * y)) := by congr 1; ring
      _ ≤ a * geo.unstable (σ * x) + b * geo.unstable (σ * y) :=
        geo.unstable_convex.2 (by simp) (by simp) ha hb hab
  have hnonneg : ∀ t, 0 ≤ f t := fun t => geo.unstable_nonneg (σ * t)
  have hzero : f 0 = 0 := by simp [f, geo.unstable_zero]
  have hsharpσ := linearSideSharp hsharp hσ
  have hu : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hfcont : Continuous f := by
    dsimp [f]
    have hmul : Continuous (fun t : ℝ => σ * t) := by fun_prop
    exact hu.comp hmul
  let controls := linearControls ha₁ ha₁a₀ hC f
  let radiusData := linearSharpRadius ha₁ f hsharpσ
  let δstar := Classical.choose radiusData
  have hδstarSpec := Classical.choose_spec radiusData
  obtain ⟨hδstar, hδstarA₁, hquadStar⟩ := hδstarSpec
  let δc := δstar / 2
  have hδc : 0 < δc := by dsimp [δc]; linarith
  have hδca₁ : δc < a₁ := by
    dsimp [δc]
    linarith
  have hquad : ∀ t ∈ Ioc 0 δc, t ^ 2 < f t := by
    intro t ht
    apply hquadStar t
    exact ⟨ht.1, lt_of_le_of_lt ht.2 (by dsimp [δc]; linarith)⟩
  have hfixed := linearFixedIntegrability hC (le_of_lt hδca₁) f hfcont.measurable
    hquad (by simpa [f] using hprofile.1)
  have hprofileLimits := profileLemma f hconvex hnonneg hzero hsharpσ
    (a₀ := geo.radius) geo.radius_pos ha₁ ha₁a₀
  have hsplit := cuspForceSplitCriteria f hconvex hnonneg hzero hsharpσ controls hδc
    (by simpa [controls, linearControls] using hδca₁)
  rcases hsplit with ⟨hlongIff, htransIff, hlongThermal, htransThermal⟩
  refine {
    controls := controls
    force_bound := ?_
    exit_small := ?_
    longitudinal_integrand := ?_
    transverse_integrand := ?_
  }
  · filter_upwards [hlinear] with z hz
    rcases hz with ⟨hz₁, hz₂⟩
    constructor
    · simpa [controls, linearControls, Rtilde, Real.sqrt_eq_rpow, mul_add] using hz₁
    · simpa [controls, linearControls, Rtilde] using hz₂
  · intro η hη
    simpa [controls, linearControls] using
      (linearExitSmall ha₁ f hprofileLimits.1 η hη)
  · have hlongIntegral (δ : ℝ) :
        (∫ t in Ioc 0 δ, (C * t + C * (t ^ 2) ^ (1 / 2 : ℝ)) / f t ∂volume) =
          (2 * C) * ∫ t in Ioc 0 δ, t / f t ∂volume := by
      calc
        _ = ∫ t in Ioc 0 δ, (2 * C) * (t / f t) ∂volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [linearSqrtSquare ht.1]
          ring
        _ = _ := by rw [integral_const_mul]
    have hlongLimit : Tendsto
        (fun δ => (f δ / cuspProfileAction f δ) *
          ∫ t in Ioc 0 δ, (C * t + C * (t ^ 2) ^ (1 / 2 : ℝ)) / f t ∂volume)
        (nhdsWithin 0 (Ioo 0 a₁)) (nhds 0) := by
      have h := hprofile.2.const_mul (2 * C)
      have heq : (fun δ => (f δ / cuspProfileAction f δ) *
          ∫ t in Ioc 0 δ, (C * t + C * (t ^ 2) ^ (1 / 2 : ℝ)) / f t ∂volume) =ᶠ[
          nhdsWithin 0 (Ioo 0 a₁)]
          (fun δ => (2 * C) * (f δ / cuspProfileAction f δ *
            ∫ t in Ioc 0 δ, t / f t ∂volume)) := by
        filter_upwards [] with δ
        rw [hlongIntegral]
        ring
      simpa using h.congr' heq.symm
    have hlongFinite : (∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ controls.a₁ ∧ ∀ δ ∈ Ioo 0 δ₀,
        (∫⁻ t in Ioc 0 δ,
          ENNReal.ofReal ((C * t + C * (t ^ 2) ^ (1 / 2 : ℝ)) / f t) ∂volume) < ⊤) := by
      refine ⟨δc, hδc, le_of_lt (by simpa [controls, linearControls] using hδca₁), ?_⟩
      intro δ hδ
      have hsubset : Ioc 0 δ ⊆ Ioc 0 δc := Ioc_subset_Ioc_right (le_of_lt hδ.2)
      have hEq : (∫⁻ t in Ioc 0 δ,
          ENNReal.ofReal ((C * t + C * (t ^ 2) ^ (1 / 2 : ℝ)) / f t) ∂volume) =
          ∫⁻ t in Ioc 0 δ, ENNReal.ofReal ((2 * C * t) / f t) ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hp := linearSqrtSquare ht.1
        rw [hp]
        congr 1
        ring
      calc
        _ = ∫⁻ t in Ioc 0 δ, ENNReal.ofReal ((2 * C * t) / f t) ∂volume := hEq
        _ ≤ ∫⁻ t in Ioc 0 δc, ENNReal.ofReal ((2 * C * t) / f t) ∂volume :=
          lintegral_mono_set hsubset
        _ < ⊤ := hfixed.1
    have hlongThermal' := hlongThermal (by norm_num [controls, linearControls])
    exact hlongIff.mpr ⟨hlongLimit, hlongFinite, hlongThermal'⟩
  · have htransEq : (∫⁻ t in Ioc 0 δc,
        ENNReal.ofReal (controls.J t ^ 2 / (Real.sqrt (f t) * controls.k t)) ∂volume) =
      ∫⁻ t in Ioc 0 δc, ENNReal.ofReal (C ^ 2 / Real.sqrt (f t)) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hfpos : 0 < f t := lt_trans (sq_pos_of_pos ht.1) (hquad t ht)
      have hreal : (C * t) ^ 2 / (Real.sqrt (f t) * t ^ 2) =
          C ^ 2 / Real.sqrt (f t) := by
        field_simp [ne_of_gt ht.1, ne_of_gt (Real.sqrt_pos.2 hfpos)]
      simpa [controls, linearControls] using congrArg ENNReal.ofReal hreal
    have htransFinite : (∫⁻ t in Ioc 0 δc,
        ENNReal.ofReal (controls.J t ^ 2 / (Real.sqrt (f t) * controls.k t)) ∂volume) < ⊤ := by
      calc
        _ = ∫⁻ t in Ioc 0 δc, ENNReal.ofReal (C ^ 2 / Real.sqrt (f t)) ∂volume := htransEq
        _ < ⊤ := hfixed.2
    have htransThermal' := htransThermal ⟨1, δc, by norm_num, hδc,
      le_rfl, by intro t ht; simp [controls, linearControls]⟩
    exact htransIff.mpr ⟨htransFinite, htransThermal'⟩

/-- Proves the general force witnesses step in the proof of Corollary (sh:cor:linear) using the
linear bounds and profile conditions. -/
theorem cuspLinearGeneralForceWitnesses {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (qa qb : Pos d)
    (geo : CuspGeometrySeparation hd U qa qb) (hsharp : CuspSharpProfile geo.unstable)
    (a₁ C : ℝ) (ha₁ : 0 < a₁) (ha₁a₀ : a₁ < geo.radius) (hC : 0 ≤ C)
    (hlinear : ∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
      ∀ᵐ z ∂(volume.restrict (Ioo 0 a₁ ×ˢ geo.transverseDomain)),
        |deriv (fun t => cuspMixedRemainder geo.chart U geo.height geo.unstable
          geo.transverse (σ * t) z.2) z.1| ≤ C * (z.1 + Real.sqrt (geo.transverse z.2)) ∧
        ‖gradient (fun y => cuspMixedRemainder geo.chart U geo.height geo.unstable
          geo.transverse (σ * z.1) y) z.2‖ ≤ C * z.1)
    (hprofile : ∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
      (∫⁻ t in Ioc 0 a₁,
        (ENNReal.ofReal (Real.sqrt (geo.unstable (σ * t))))⁻¹ ∂volume) < ⊤ ∧
      Tendsto (fun δ => geo.unstable (σ * δ) /
        cuspProfileAction (fun t => geo.unstable (σ * t)) δ *
          ∫ t in Ioc 0 δ, t / geo.unstable (σ * t) ∂volume)
        (nhdsWithin 0 (Ioo 0 a₁)) (nhds 0)) :
    ∃ force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y),
      force.negative.controls.a₁ = a₁ ∧ force.positive.controls.a₁ = a₁ ∧
      (force.negative.controls.F = fun t => C * t) ∧
      (force.positive.controls.F = fun t => C * t) ∧
      (force.negative.controls.J = fun t => C * t) ∧
      (force.positive.controls.J = fun t => C * t) ∧
      force.negative.controls.C_R = C ∧ force.positive.controls.C_R = C ∧
      force.negative.controls.b = (1 / 2 : ℝ) ∧ force.positive.controls.b = (1 / 2 : ℝ) ∧
      (force.negative.controls.k = fun t => t ^ 2) ∧
      (force.positive.controls.k = fun t => t ^ 2) := by
  have _hUlip : LocallyLipschitz U := hUlip
  let hnegLinear := hlinear (-1) (by norm_num)
  let hnegProfile := hprofile (-1) (by norm_num)
  let hposLinear := hlinear 1 (by norm_num)
  let hposProfile := hprofile 1 (by norm_num)
  let force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y) :=
    ⟨linearGeneralForceSide geo hsharp a₁ C ha₁ ha₁a₀ hC (σ := -1) (by norm_num)
        hnegLinear hnegProfile,
      linearGeneralForceSide geo hsharp a₁ C ha₁ ha₁a₀ hC (σ := 1) (by norm_num)
        hposLinear hposProfile⟩
  refine ⟨force, ?_⟩
  simp [force, linearGeneralForceSide, linearControls]

end GKEK.Internal.Cusp

end
