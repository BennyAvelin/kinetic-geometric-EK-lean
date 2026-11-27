/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Transverse thermal profile estimate

The transverse thermal step in the proof of Lemma (sh:lem:profile), with. Rescaling by
`t = sqrt ε * u` gives an expanding interval and the integrable majorant `1 / (1 + u^2)`. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace GKEK.Internal.Cusp

private def profileThermalCore (f : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  (1 + u ^ 2)⁻¹ * (Real.sqrt (1 + f (Real.sqrt ε * u) / ε))⁻¹

private def profileThermalKernel (f : ℝ → ℝ) (δ ε u : ℝ) : ℝ :=
  (Set.Ioc 0 (δ / Real.sqrt ε)).indicator (profileThermalCore f ε) u

private lemma profileThermalCore_le (f : ℝ → ℝ) (ε u : ℝ)
    (hε : 0 < ε) (hnonneg : ∀ t, 0 ≤ f t) :
    profileThermalCore f ε u ≤ (1 + u ^ 2)⁻¹ := by
  have harg : 1 ≤ 1 + f (Real.sqrt ε * u) / ε := by
    have hquot : 0 ≤ f (Real.sqrt ε * u) / ε :=
      div_nonneg (hnonneg _) (le_of_lt hε)
    linarith
  have hroot : 1 ≤ Real.sqrt (1 + f (Real.sqrt ε * u) / ε) :=
    Real.one_le_sqrt.mpr harg
  have hfac : 0 ≤ (1 + u ^ 2)⁻¹ := by positivity
  dsimp [profileThermalCore]
  calc
    (1 + u ^ 2)⁻¹ * (Real.sqrt (1 + f (Real.sqrt ε * u) / ε))⁻¹
      ≤ (1 + u ^ 2)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hroot) hfac
    _ = (1 + u ^ 2)⁻¹ := by ring

private lemma profileThermalCore_tendsto_zero (f : ℝ → ℝ) (u : ℝ)
    (hu : 0 < u)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop) :
    Tendsto (fun ε : ℝ => profileThermalCore f ε u) (𝓝[>] 0) (𝓝 0) := by
  let F : Filter ℝ := 𝓝[>] 0
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε) F (𝓝 0) := by
    have hcont : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
    simpa [F] using hcont.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hargT : Tendsto (fun ε : ℝ => Real.sqrt ε * u) F (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using hsqrt.mul_const u
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos (Real.sqrt_pos.mpr hε) hu
  have hratioT :
      Tendsto (fun ε : ℝ => f (Real.sqrt ε * u) / (Real.sqrt ε * u) ^ 2 * u ^ 2) F atTop :=
    (hsharp.comp hargT).atTop_mul_const (sq_pos_of_pos hu)
  have hratioEq :
      (fun ε : ℝ => f (Real.sqrt ε * u) / ε) =ᶠ[F]
        fun ε => f (Real.sqrt ε * u) / (Real.sqrt ε * u) ^ 2 * u ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hrpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
    have hden : (Real.sqrt ε * u) ^ 2 = ε * u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hεpos)]
    rw [hden]
    field_simp
  have hratioT' : Tendsto (fun ε : ℝ => f (Real.sqrt ε * u) / ε) F atTop :=
    hratioT.congr' hratioEq.symm
  have hplusT : Tendsto (fun ε : ℝ => 1 + f (Real.sqrt ε * u) / ε) F atTop :=
    tendsto_const_nhds.add_atTop hratioT'
  have hinvT : Tendsto
      (fun ε : ℝ => (Real.sqrt (1 + f (Real.sqrt ε * u) / ε))⁻¹) F (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hplusT)
  simpa [profileThermalCore] using hinvT.const_mul ((1 + u ^ 2)⁻¹)

private lemma profileThermalRescale (f : ℝ → ℝ) (δ ε : ℝ) (hδ : 0 < δ)
    (hε : 0 < ε) (hnonneg : ∀ t, 0 ≤ f t) :
    ε * ∫ t in Set.Icc (0 : ℝ) δ,
        (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume =
      ∫ u, profileThermalKernel f δ ε u ∂volume := by
  let r : ℝ := Real.sqrt ε
  let B : ℝ := δ / r
  let g : ℝ → ℝ := fun t => (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹
  have hr : 0 < r := by dsimp [r]; exact Real.sqrt_pos.mpr hε
  have hB : 0 < B := by dsimp [B]; exact div_pos hδ hr
  have hsub := intervalIntegral.integral_comp_mul_right
    (f := fun t => (ε * r) * g t) (a := 0) (b := B) (c := r) hr.ne'
  have hscale :
      ε * ∫ t in Set.Icc (0 : ℝ) δ, g t ∂volume =
        ∫ u in (0 : ℝ)..B, (ε * r) * g (u * r) ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ.le]
    rw [hsub]
    dsimp [B]
    rw [zero_mul, div_mul_cancel₀ δ hr.ne']
    rw [intervalIntegral.integral_const_mul]
    field_simp [ne_of_gt hr]
  have hcore : ∀ u, (ε * r) * g (u * r) = profileThermalCore f ε u := by
    intro u
    have hsum : ε + (r * u) ^ 2 = ε * (1 + u ^ 2) := by
      rw [mul_pow]
      rw [Real.sq_sqrt (le_of_lt hε)]
      ring
    have hrootArg :
        ε + f (r * u) = ε * (1 + f (r * u) / ε) := by
      field_simp
    have hroot : Real.sqrt (ε + f (r * u)) = r *
        Real.sqrt (1 + f (r * u) / ε) := by
      rw [hrootArg, Real.sqrt_mul (le_of_lt hε)]
    change (ε * r) *
        (Real.sqrt (ε + f (u * r)) * (ε + (u * r) ^ 2))⁻¹ =
      (1 + u ^ 2)⁻¹ *
        (Real.sqrt (1 + f (Real.sqrt ε * u) / ε))⁻¹
    rw [mul_comm u r, hroot, hsum, mul_comm r u]
    have hdenpos : 0 < 1 + f (Real.sqrt ε * u) / ε := by
      have hq : 0 ≤ f (Real.sqrt ε * u) / ε :=
        div_nonneg (hnonneg _) (le_of_lt hε)
      linarith
    have hspos : 0 < Real.sqrt (1 + f (Real.sqrt ε * u) / ε) :=
      Real.sqrt_pos.mpr (by linarith)
    have huPos : 0 < 1 + u ^ 2 := by positivity
    field_simp [ne_of_gt hε, ne_of_gt hr, ne_of_gt hspos, ne_of_gt huPos]
  calc
    ε * ∫ t in Set.Icc (0 : ℝ) δ, g t ∂volume =
        ∫ u in (0 : ℝ)..B, (ε * r) * g (u * r) ∂volume := hscale
    _ = ∫ u in Set.Ioc 0 B, profileThermalCore f ε u ∂volume := by
      rw [intervalIntegral.integral_of_le hB.le]
      exact integral_congr_ae (ae_of_all _ hcore)
    _ = ∫ u, profileThermalKernel f δ ε u ∂volume := by
      change (∫ u in Set.Ioc 0 B, profileThermalCore f ε u ∂volume) =
        ∫ u, (Set.Ioc 0 B).indicator (profileThermalCore f ε) u ∂volume
      exact (integral_indicator measurableSet_Ioc).symm

/-- Proves the transverse thermal step in the proof of Lemma (sh:lem:profile), using the rescaling
argument. -/
theorem profileTransverseThermal (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {a₀ δ : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδa₀ : δ < a₀) :
    Tendsto
      (fun ε : ℝ => ε * ∫ t in Set.Icc (0 : ℝ) δ,
        (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  have _sourceZero : f 0 = 0 := hzero
  have _sourceRadius : 0 < a₀ := ha₀
  have _sourceEndpoint : δ < a₀ := hδa₀
  have hfcont : Continuous f := by
    apply continuousOn_univ.mp
    exact hconvex.continuousOn isOpen_univ
  let F : Filter ℝ := 𝓝[>] 0
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε) F (𝓝 0) := by
    have hcont : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
    simpa [F] using hcont.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hDCT : Tendsto
      (fun ε : ℝ => ∫ u, profileThermalKernel f δ ε u ∂volume) F
        (𝓝 (∫ _u : ℝ, (0 : ℝ) ∂volume)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (f := fun _ : ℝ => (0 : ℝ))
      (bound := fun u => (1 + u ^ 2)⁻¹)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcoreMeas : Measurable (profileThermalCore f ε) := by
        change Measurable (fun u =>
          (1 + u ^ 2)⁻¹ * (Real.sqrt (1 + f (Real.sqrt ε * u) / ε))⁻¹)
        fun_prop
      exact (hcoreMeas.indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards with u
      have hbound := profileThermalCore_le f ε u hε hnonneg
      have hnonnegKernel : 0 ≤ profileThermalKernel f δ ε u :=
        Set.indicator_nonneg (fun _ _ => by
          dsimp [profileThermalCore]
          positivity) u
      have hkernelBound : profileThermalKernel f δ ε u ≤ (1 + u ^ 2)⁻¹ := by
        by_cases hu : u ∈ Set.Ioc 0 (δ / Real.sqrt ε)
        · simpa [profileThermalKernel, hu] using hbound
        · simp only [profileThermalKernel, Set.indicator_apply, ite_eq_right hu]
          exact inv_nonneg.mpr (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonnegKernel]
      exact hkernelBound
    · exact integrable_inv_one_add_sq
    · filter_upwards with u
      by_cases hu : 0 < u
      · have hcorelim := profileThermalCore_tendsto_zero f u hu hsharp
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
        have heq :
            (fun ε => profileThermalKernel f δ ε u) =ᶠ[F]
              fun ε => profileThermalCore f ε u := by
          filter_upwards [hinside] with ε hε
          simp [profileThermalKernel, hε]
        exact Filter.Tendsto.congr' heq.symm hcorelim
      · have hnot : ∀ ε, u ∉ Set.Ioc (0 : ℝ) (δ / Real.sqrt ε) := by
          intro ε
          simp only [Set.mem_Ioc]
          exact fun h => hu h.1
        have heq : (fun ε => profileThermalKernel f δ ε u) =ᶠ[F] fun _ => 0 := by
          filter_upwards with ε
          simp [profileThermalKernel, hnot ε]
        exact Filter.Tendsto.congr' heq.symm
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) F (𝓝 0))
  have hDCT0 : Tendsto
      (fun ε : ℝ => ∫ u, profileThermalKernel f δ ε u ∂volume) F (𝓝 0) := by
    simpa using hDCT
  have hmain : Tendsto
      (fun ε : ℝ => ε * ∫ t in Set.Icc (0 : ℝ) δ,
        (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume) F (𝓝 0) :=
    hDCT0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (profileThermalRescale f δ ε hδ hε hnonneg).symm)
  simpa [F] using hmain

end GKEK.Internal.Cusp

end
