/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcThmBogDivergence
public import GeometricKineticEK.Helper.Wells.BcThmBogSmoothDataLimit
public import GeometricKineticEK.Helper.Wells.BcThmBogUnitCubeRescaling
import TauCeti.Analysis.Distribution.TestFunction.Lp
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Bogovskii right inverse on a cube
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal Distributions InnerProductSpace
set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem bcBog_unitProfile_properties {n : ℕ}
    (θ : GKEK.Pos n → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθcompact : HasCompactSupport θ)
    (hsupp : tsupport θ ⊆ Metric.ball (0 : GKEK.Pos n) 1)
    (hint : ∫ x, θ x ∂volume = 1) :
    ContDiff ℝ ∞ (bogovskiiUnitProfile θ) ∧
      HasCompactSupport (bogovskiiUnitProfile θ) ∧
      tsupport (bogovskiiUnitProfile θ) ⊆ Metric.ball 0 (1 / 2) ∧
      ∫ x, bogovskiiUnitProfile θ x ∂volume = 1 := by
  let ψ := bogovskiiUnitProfile θ
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞ (fun x => (2 : ℝ) ^ n * θ (2 • x))
    fun_prop
  have hψ_compact : HasCompactSupport ψ := by
    change HasCompactSupport (fun x => (2 : ℝ) ^ n * θ (2 • x))
    exact (hθcompact.comp_smul (by norm_num : (2 : ℝ) ≠ 0)).mul_left
  have hts_comp : tsupport ψ ⊆ tsupport (fun x : GKEK.Pos n => θ ((2 : ℝ) • x)) := by
    change tsupport ((fun r : ℝ => (2 : ℝ) ^ n * r) ∘
      fun x : GKEK.Pos n => θ ((2 : ℝ) • x)) ⊆ _
    apply tsupport_comp_subset (g := fun r : ℝ => (2 : ℝ) ^ n * r)
      (f := fun x : GKEK.Pos n => θ ((2 : ℝ) • x))
    simp
  let e : GKEK.Pos n ≃ₜ GKEK.Pos n := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  have he_fun : (fun x : GKEK.Pos n => (2 : ℝ) • x) = e := funext fun _ => rfl
  have hfun : (fun x : GKEK.Pos n => θ ((2 : ℝ) • x)) = θ ∘ e := by
    funext x
    exact congrArg θ (congrFun he_fun x)
  have hts_eq : tsupport (fun x : GKEK.Pos n => θ ((2 : ℝ) • x)) =
      (fun x => (2 : ℝ) • x) ⁻¹' tsupport θ := by
    calc
      _ = tsupport (θ ∘ e) := by rw [hfun]
      _ = e ⁻¹' tsupport θ := tsupport_comp_eq_preimage θ e
      _ = _ := by rw [← he_fun]
  have hψ_support : tsupport ψ ⊆ Metric.ball (0 : GKEK.Pos n) (1 / 2) := by
    intro x hx
    have hxθ : (2 : ℝ) • x ∈ tsupport θ := by
      have := hts_eq ▸ hts_comp hx
      simpa using this
    have hb := hsupp hxθ
    rw [Metric.mem_ball, dist_zero_right] at hb ⊢
    change ‖(2 : ℝ) • x‖ < 1 at hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
    nlinarith [norm_nonneg x]
  have hscale : (∫ x, θ ((2 : ℝ) • x) ∂volume) =
      (2 ^ n : ℝ)⁻¹ * ∫ x, θ x ∂volume := by
    calc
      _ = |((2 : ℝ) ^ Module.finrank ℝ (GKEK.Pos n))⁻¹| • ∫ x, θ x ∂volume :=
        Measure.integral_comp_smul volume θ 2
      _ = _ := by simp [finrank_euclideanSpace, smul_eq_mul]
  have hψ_unit : ∫ x, ψ x ∂volume = 1 := by
    change ∫ x, (2 : ℝ) ^ n * θ (2 • x) ∂volume = 1
    rw [integral_const_mul, hscale, hint]
    field_simp
  exact ⟨hψ_smooth, hψ_compact, hψ_support, hψ_unit⟩

private theorem bcBog_scaledProfile_properties {n : ℕ}
    (c : GKEK.Pos n) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (θ ψ : GKEK.Pos n → ℝ)
    (hθ_smooth : ContDiff ℝ ∞ θ)
    (hθcompact : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ Metric.ball (0 : GKEK.Pos n) 1)
    (hint : ∫ x, θ x ∂volume = 1)
    (hψ : ψ = bogovskiiUnitProfile θ)
    (omegaFun : GKEK.Pos n → ℝ)
    (hω : omegaFun = fun x => (ℓ / 2) ^ (-(n : ℝ)) *
      θ ((ℓ / 2)⁻¹ • (x - c))) :
    ContDiff ℝ ∞ omegaFun ∧ HasCompactSupport omegaFun ∧
      tsupport omegaFun ⊆ Metric.ball c (ℓ / 2) ∧
      (omegaFun = fun x => (1 / ℓ) ^ n * ψ ((1 / ℓ) • (x - c))) ∧
      (∫ x, omegaFun x ∂volume = 1) := by
  subst ψ
  have hρ : 0 < ℓ / 2 := by linarith
  have hω_smooth : ContDiff ℝ ∞ omegaFun := by
    rw [hω]
    exact contDiff_const.mul (hθ_smooth.comp (by fun_prop))
  have hω_compact : HasCompactSupport omegaFun := by
    rw [hω]
    let a : ℝ := ℓ / 2
    have ha : a ≠ 0 := ne_of_gt hρ
    let e : GKEK.Pos n ≃ₜ GKEK.Pos n :=
      (Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero a⁻¹ (by positivity))
    have he : (fun x : GKEK.Pos n => a⁻¹ • (x - c)) = e := by
      funext x
      simp [e, Homeomorph.trans_apply, Homeomorph.subRight, a]
    change HasCompactSupport (fun x => a ^ (-(n : ℝ)) * (θ ∘ e) x)
    exact (hθcompact.comp_homeomorph e).mul_left
  have hω_support : tsupport omegaFun ⊆ Metric.ball c (ℓ / 2) := by
    rw [hω]
    let a : ℝ := ℓ / 2
    let e : GKEK.Pos n ≃ₜ GKEK.Pos n :=
      (Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero a⁻¹
        (by positivity))
    have he : (fun x : GKEK.Pos n => a⁻¹ • (x - c)) = e := by
      funext x
      simp [e, Homeomorph.trans_apply, Homeomorph.subRight, a]
    have hcomp : tsupport (fun x : GKEK.Pos n => a ^ (-(n : ℝ)) * θ (a⁻¹ • (x-c))) ⊆
        tsupport (fun x : GKEK.Pos n => θ (a⁻¹ • (x-c))) := by
      change tsupport ((fun r : ℝ => a ^ (-(n : ℝ)) * r) ∘
        fun x : GKEK.Pos n => θ (a⁻¹ • (x-c))) ⊆ _
      apply tsupport_comp_subset (g := fun r : ℝ => a ^ (-(n : ℝ)) * r)
        (f := fun x : GKEK.Pos n => θ (a⁻¹ • (x-c)))
      simp
    have hfun : (fun x : GKEK.Pos n => θ (a⁻¹ • (x-c))) = θ ∘ e := by
      funext x
      exact congrArg θ (congrFun he x)
    have hts : tsupport (fun x : GKEK.Pos n => θ (a⁻¹ • (x-c))) =
        (fun x => a⁻¹ • (x-c)) ⁻¹' tsupport θ := by
      calc
        _ = tsupport (θ ∘ e) := by rw [hfun]
        _ = e ⁻¹' tsupport θ := tsupport_comp_eq_preimage θ e
        _ = _ := by rw [← he]
    intro x hx
    have hxθ : a⁻¹ • (x-c) ∈ tsupport θ := by
      have := hts ▸ hcomp hx
      simpa using this
    have hb := hθ_support hxθ
    rw [Metric.mem_ball, dist_zero_right] at hb
    rw [Metric.mem_ball, dist_eq_norm]
    have hb' : (ℓ / 2)⁻¹ * ‖x-c‖ < 1 := by
      change ‖a⁻¹ • (x-c)‖ < 1 at hb
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)] at hb
      simpa [a, norm_sub_rev, mul_comm] using hb
    have hnorm : ‖x-c‖ < ℓ / 2 := by
      have hb'' : ‖x-c‖ / (ℓ / 2) < 1 := by
        simpa [div_eq_mul_inv, mul_comm] using hb'
      simpa using (div_lt_iff₀ hρ).mp hb''
    exact hnorm
  have hω_formula : omegaFun = fun x => (1 / ℓ) ^ n *
      bogovskiiUnitProfile θ ((1 / ℓ) • (x-c)) := by
    funext x
    rw [hω]
    simp only [bogovskiiUnitProfile]
    have harg : (2 : ℝ) • ((1 / ℓ) • (x-c)) = (ℓ / 2)⁻¹ • (x-c) := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [harg]
    have hpow : (1 / ℓ : ℝ) ^ n * (2 : ℝ) ^ n = (ℓ / 2 : ℝ) ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      have hbase : 2 / ℓ = (ℓ / 2)⁻¹ := by field_simp
      calc
        (1 / ℓ : ℝ) ^ n * (2 : ℝ) ^ n = (2 / ℓ) ^ n := by
          rw [div_pow]
          ring
        _ = ((ℓ / 2) ^ n)⁻¹ := by rw [hbase, inv_pow]
    calc
      (ℓ / 2 : ℝ) ^ (-(n : ℝ)) * θ ((ℓ / 2)⁻¹ • (x-c)) =
          ((1 / ℓ : ℝ) ^ n * (2 : ℝ) ^ n) * θ ((ℓ / 2)⁻¹ • (x-c)) := by rw [← hpow]
      _ = (1 / ℓ : ℝ) ^ n * (2 ^ n * θ ((ℓ / 2)⁻¹ • (x-c))) := by ring
  have hψ_unit := (bcBog_unitProfile_properties θ hθ_smooth hθcompact hθ_support hint).2.2.2
  have hshift (g : GKEK.Pos n → ℝ) :
      ∫ x, g (x-c) ∂volume = ∫ x, g x ∂volume := by
    let G : GKEK.Pos n → ℝ := g
    have h := (measurePreserving_add_left volume (-c)).integral_comp
      (Homeomorph.addLeft (-c)).measurableEmbedding G
    simpa [G, sub_eq_add_neg, add_comm] using h
  have hscale (g : GKEK.Pos n → ℝ) :
      ∫ x, g (ℓ⁻¹ • x) ∂volume = ℓ ^ n * ∫ x, g x ∂volume := by
    calc
      _ = |((ℓ⁻¹) ^ Module.finrank ℝ (GKEK.Pos n))⁻¹| • ∫ x, g x ∂volume :=
        Measure.integral_comp_smul volume g ℓ⁻¹
      _ = _ := by
        simp [finrank_euclideanSpace, inv_pow, abs_of_pos hℓ, smul_eq_mul]
  have hω_unit : ∫ x, omegaFun x ∂volume = 1 := by
    rw [hω_formula, integral_const_mul]
    calc
      _ = (1 / ℓ : ℝ) ^ n * ∫ x, bogovskiiUnitProfile θ ((1 / ℓ) • x) ∂volume := by
        congr 1
        exact hshift (fun x => bogovskiiUnitProfile θ ((1 / ℓ) • x))
      _ = (1 / ℓ : ℝ) ^ n * (ℓ ^ n * ∫ x, bogovskiiUnitProfile θ x ∂volume) := by
        congr 1
        simpa [one_div] using hscale (bogovskiiUnitProfile θ)
      _ = 1 := by
        have hpow : (1 / ℓ : ℝ) ^ n * ℓ ^ n = 1 := by
          rw [one_div, ← mul_pow, inv_mul_cancel₀ hℓ.ne', one_pow]
        rw [hψ_unit]
        calc
          (1 / ℓ : ℝ) ^ n * (ℓ ^ n * 1) = ((1 / ℓ : ℝ) ^ n * ℓ ^ n) * 1 := by ring
          _ = 1 := by rw [hpow]; ring
  exact ⟨hω_smooth, hω_compact, hω_support, hω_formula, hω_unit⟩

private theorem bcBog_smooth_approximation {n : ℕ}
    (f : GKEK.Pos n → ℝ)
    (hf : MemLp f 2 (volume.restrict
      {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2})) :
    ∃ g : ℕ → GKEK.Pos n → ℝ,
      (∀ m, ContDiff ℝ ∞ (g m) ∧ HasCompactSupport (g m) ∧
        tsupport (g m) ⊆ {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}) ∧
      Tendsto (fun m => (eLpNorm (fun x => g m x - f x) 2
        (volume.restrict {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2})).toReal)
        atTop (𝓝 0) := by
  classical
  let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i| < 1 / 2}
  have hQopen : IsOpen Q := by
    have hEq : Q = ⋂ i : Fin n, {x : GKEK.Pos n | |x i| < 1 / 2} := by
      ext x
      simp [Q]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))))
        continuous_const
  let Ω : TopologicalSpace.Opens (GKEK.Pos n) := ⟨Q, hQopen⟩
  let inc : Ω → GKEK.Pos n := Subtype.val
  let μ : Measure Ω := volume.comap inc
  letI bcBogSmoothApproxRegular : μ.Regular :=
    Measure.Regular.comap' volume hQopen.isOpenEmbedding_subtypeVal
  letI bcBogSmoothApproxFactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hmap : Measure.map inc μ = volume.restrict Q := by
    convert (map_comap_subtype_coe hQopen.measurableSet volume) using 1
  have hmp : MeasurePreserving inc μ (volume.restrict Q) :=
    ⟨measurable_subtype_coe, hmap⟩
  have hfΩ : MemLp (fun x : Ω => f x) 2 μ := hf.comp_measurePreserving hmp
  let fLp : Lp ℝ 2 μ := hfΩ.toLp (fun x : Ω => f x)
  let T : 𝓓^{(⊤ : ℕ∞)}(Ω, ℝ) → Lp ℝ 2 μ := TestFunction.toLp 2 μ
  have hT_dense : DenseRange T := by
    simpa [T] using (TestFunction.denseRange_toLp (Ω := Ω) (F := ℝ)
      (n := (⊤ : ℕ∞)) (p := (2 : ℝ≥0∞)) (μ := μ) (by norm_num))
  let φ : ℕ → 𝓓^{(⊤ : ℕ∞)}(Ω, ℝ) := fun m =>
    Classical.choose (hT_dense.exists_dist_lt fLp
      (ε := 1 / ((m : ℝ) + 1)) (by positivity))
  have hφ_dist (m : ℕ) : dist fLp (T (φ m)) < 1 / ((m : ℝ) + 1) :=
    Classical.choose_spec (hT_dense.exists_dist_lt fLp
      (ε := 1 / ((m : ℝ) + 1)) (by positivity))
  let g : ℕ → GKEK.Pos n → ℝ := fun m => φ m
  have hg_data (m : ℕ) : ContDiff ℝ ∞ (g m) ∧ HasCompactSupport (g m) ∧
      tsupport (g m) ⊆ Q := by
    exact ⟨(φ m).contDiff, (φ m).hasCompactSupport, (φ m).tsupport_subset⟩
  have herror (m : ℕ) :
      (eLpNorm (fun x => g m x - f x) 2 (volume.restrict Q)).toReal <
        1 / ((m : ℝ) + 1) := by
    have hcoe : (fun x : Ω => f x - φ m x) =ᵐ[μ]
        (fun x => fLp x - T (φ m) x) := by
      filter_upwards [hfΩ.coeFn_toLp, TestFunction.coeFn_toLp (p := (2 : ℝ≥0∞))
        (μ := μ) (φ m)] with x hfx hφx
      simp [fLp, T, hfx, hφx]
    have hsm : AEStronglyMeasurable (fun x : GKEK.Pos n => f x - φ m x)
        (volume.restrict Q) :=
      hf.aestronglyMeasurable.sub ((φ m).continuous.aestronglyMeasurable)
    have hmeasure : eLpNorm (fun x : Ω => f x - φ m x) 2 μ =
        eLpNorm (fun x : GKEK.Pos n => f x - φ m x) 2 (volume.restrict Q) := by
      change eLpNorm ((fun x : GKEK.Pos n => f x - φ m x) ∘ inc) 2 μ = _
      exact eLpNorm_comp_measurePreserving hsm hmp
    have hnorm : eLpNorm (fun x : Ω => f x - φ m x) 2 μ =
        eLpNorm (fun x => fLp x - T (φ m) x) 2 μ := eLpNorm_congr_ae hcoe
    have hdist : dist fLp (T (φ m)) =
        (eLpNorm (fun x : GKEK.Pos n => f x - φ m x) 2 (volume.restrict Q)).toReal := by
      rw [Lp.dist_def]
      calc
        _ = (eLpNorm (fun x : Ω => f x - φ m x) 2 μ).toReal := by
          congr 1
          change eLpNorm (fun x : Ω => fLp x - T (φ m) x) 2 μ =
            eLpNorm (fun x : Ω => f x - φ m x) 2 μ
          exact hnorm.symm
        _ = _ := by rw [hmeasure]
    have h := hφ_dist m
    rw [hdist] at h
    have hneg : eLpNorm (fun x => g m x - f x) 2 (volume.restrict Q) =
        eLpNorm (fun x => f x - g m x) 2 (volume.restrict Q) := by
      have heq : (fun x => g m x - f x) = -(fun x => f x - g m x) := by
        funext x
        change g m x - f x = -(f x - g m x)
        ring
      rw [heq, eLpNorm_neg]
    simpa [hneg] using h
  have hden : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop b)] with m hm
      linarith
    exact tendsto_inv_atTop_zero.comp htop
  have hconv : Tendsto
      (fun m => (eLpNorm (fun x => g m x - f x) 2 (volume.restrict Q)).toReal)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hden
    · intro m
      exact ENNReal.toReal_nonneg
    · intro m
      simpa [one_div] using (le_of_lt (herror m))
  exact ⟨g, hg_data, hconv⟩

private theorem bcBog_unitCube_volume (n : ℕ) :
    volume {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2} = 1 := by
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ
    (fun _ : Fin n => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
  have hMP : MeasurePreserving (fun x : GKEK.Pos n => x.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have hpre : (fun x : GKEK.Pos n => x.ofLp) ⁻¹' Q =
      {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2} := by
    ext x
    simp [Q, abs_lt]
  have hQmeas : MeasurableSet Q :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  calc
    volume {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2} = volume Q := by
      rw [← hpre]
      exact hMP.measure_preimage hQmeas.nullMeasurableSet
    _ = ∏ i : Fin n, ENNReal.ofReal ((1 / 2 : ℝ) - (-(1 / 2 : ℝ))) := by
      simpa [Q] using (Real.volume_pi_Ioo
        (a := fun _ : Fin n => -(1 / 2 : ℝ))
        (b := fun _ : Fin n => (1 / 2 : ℝ)))
    _ = 1 := by norm_num [ENNReal.ofReal_pow]

private theorem bcBog_integral_eq_restrict_of_tsupport {n : ℕ}
    (g : GKEK.Pos n → ℝ) (Q : Set (GKEK.Pos n))
    (hQ : MeasurableSet Q) (hsupp : tsupport g ⊆ Q)
    (hg : Integrable g volume) :
    ∫ x, g x ∂volume = ∫ x in Q, g x ∂volume := by
  have hzero : ∫ x in Qᶜ, g x ∂volume = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem hQ.compl] with x hx
    by_contra hne
    exact hx (hsupp (subset_tsupport g hne))
  have hsplit := integral_add_compl hQ hg
  linarith

/-- The Bogovskii right inverse on a cube. Approximate zero-mean `L²` data by smooth compactly
supported zero-mean data, correcting each approximant with the fixed unit-mass profile. -/
theorem bc_bog_meanZero_smooth_approximation {n : ℕ}
    (ψ : GKEK.Pos n → ℝ)
    (hψsmooth : ContDiff ℝ ∞ ψ) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ Metric.ball (0 : GKEK.Pos n) (1 / 2))
    (hψunit : ∫ x, ψ x ∂volume = 1)
    (f : GKEK.Pos n → ℝ)
    (hf : MemLp f 2 (volume.restrict
      {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}))
    (hmean : ∫ x in {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2},
      f x ∂volume = 0) :
    ∃ g : ℕ → GKEK.Pos n → ℝ,
      (∀ m, ContDiff ℝ ∞ (g m) ∧ HasCompactSupport (g m) ∧
        tsupport (g m) ⊆ {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2} ∧
        ∫ x in {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2},
          g m x ∂volume = 0) ∧
      Tendsto (fun m => (eLpNorm (g m - f) 2
        (volume.restrict {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2})).toReal)
        atTop (𝓝 0) := by
  classical
  let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i| < 1 / 2}
  let μ : Measure (GKEK.Pos n) := volume.restrict Q
  have hQopen : IsOpen Q := by
    have hEq : Q = ⋂ i : Fin n, {x : GKEK.Pos n | |x i| < 1 / 2} := by
      ext x
      simp [Q]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))))
        continuous_const
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hQvolume : volume Q = 1 := by
    simpa [Q] using bcBog_unitCube_volume n
  have hμvolume : μ Set.univ = 1 := by simp [μ, hQvolume]
  letI bcBogMeanApproxFinite : IsFiniteMeasure μ :=
    ⟨by simp [μ, hQvolume]⟩
  letI bcBogMeanApproxFactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨g, hgdata, happrox⟩ := bcBog_smooth_approximation f hf
  have hψcube : tsupport ψ ⊆ Q := by
    intro x hx i
    have hball := hψsupport hx
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hcoord : |x i| ≤ ‖x‖ := by
      rw [EuclideanSpace.norm_eq]
      apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun k _ =>
        sq_nonneg ‖x k‖)).2
      have hsum : ‖x i‖ ^ 2 ≤ ∑ k : Fin n, ‖x k‖ ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (fun k hk => sq_nonneg ‖x k‖) (Finset.mem_univ i)
      simpa [Real.norm_eq_abs, sq_abs] using hsum
    exact hcoord.trans_lt hball
  have hψmem : MemLp ψ 2 μ :=
    (hψsmooth.continuous.memLp_of_hasCompactSupport hψcompact).mono_measure
      Measure.restrict_le_self
  have hψint : Integrable ψ volume :=
    hψsmooth.continuous.integrable_of_hasCompactSupport hψcompact
  have hψintQ : ∫ x, ψ x ∂μ = 1 := by
    have h := bcBog_integral_eq_restrict_of_tsupport ψ Q hQmeas hψcube hψint
    simpa [μ] using h.symm.trans hψunit
  have hfint : Integrable f μ := hf.integrable (by norm_num)
  have hfgmem (m : ℕ) : MemLp (g m) 2 μ := by
    have hgvol : MemLp (g m) 2 volume :=
      (hgdata m).1.continuous.memLp_of_hasCompactSupport (hgdata m).2.1
    exact hgvol.mono_measure Measure.restrict_le_self
  have honeMem : MemLp (fun _ : GKEK.Pos n => (1 : ℝ)) 2 μ := by
    simpa using (memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (1 : ℝ))
  let fLp : Lp ℝ 2 μ := hf.toLp f
  let gLp : ℕ → Lp ℝ 2 μ := fun m => (hfgmem m).toLp (g m)
  let oneLp : Lp ℝ 2 μ := honeMem.toLp (fun _ : GKEK.Pos n => (1 : ℝ))
  letI bcBogMeanApproxInner : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    MeasureTheory.L2.innerProductSpace (α := GKEK.Pos n) (E := ℝ) (μ := μ)
  have hdist : Tendsto (fun m => dist (gLp m) fLp) atTop (𝓝 0) := by
    apply Filter.tendsto_congr' ?_ |>.mpr happrox
    filter_upwards [] with m
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [(hfgmem m).coeFn_toLp, hf.coeFn_toLp] with x hg hf
    simp [gLp, fLp, hg, hf]
  have hgLp : Tendsto gLp atTop (𝓝 fLp) :=
    tendsto_iff_dist_tendsto_zero.mpr hdist
  let b : ℕ → ℝ := fun m => ∫ x, (g m x - f x) ∂μ
  let deltaLp : ℕ → Lp ℝ 2 μ := fun m => gLp m - fLp
  have hdeltaLp : Tendsto deltaLp atTop (𝓝 0) := by
    have h := hgLp.sub_const fLp
    simpa [deltaLp] using h
  have hpair : Tendsto (fun m => (deltaLp m, oneLp)) atTop
      (𝓝 ((0 : Lp ℝ 2 μ), oneLp)) :=
    by
      simpa only [nhds_prod_eq] using hdeltaLp.prodMk
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => oneLp) atTop (𝓝 oneLp))
  have hinner : Tendsto (fun m => ⟪deltaLp m, oneLp⟫_ℝ) atTop (𝓝 0) := by
    have hcont : Continuous (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ => ⟪p.1, p.2⟫_ℝ) :=
      continuous_inner
    have h := (hcont.tendsto ((0 : Lp ℝ 2 μ), oneLp)).comp hpair
    have hzero : ⟪(0 : Lp ℝ 2 μ), oneLp⟫_ℝ = 0 := by simp
    rw [hzero] at h
    apply Filter.tendsto_congr' ?_ |>.mpr h
    filter_upwards [] with m
    rfl
  have hb : Tendsto b atTop (𝓝 0) := by
    apply Filter.tendsto_congr' ?_ |>.mpr hinner
    filter_upwards [] with m
    change ∫ x, (g m x - f x) ∂μ = ⟪deltaLp m, oneLp⟫_ℝ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (gLp m) fLp, (hfgmem m).coeFn_toLp,
      hf.coeFn_toLp, honeMem.coeFn_toLp] with x hsub hg hf hone
    change g m x - f x = ⟪(gLp m - fLp) x, oneLp x⟫_ℝ
    rw [hsub]
    have hg' : gLp m x = g m x := by simpa [gLp] using hg
    have hf' : fLp x = f x := by simpa [fLp] using hf
    have hone' : oneLp x = 1 := by simpa [oneLp] using hone
    change g m x - f x = ⟪gLp m x - fLp x, oneLp x⟫_ℝ
    rw [hg', hf', hone']
    simp
  let g₀ : ℕ → GKEK.Pos n → ℝ := fun m x => g m x - b m * ψ x
  have hg₀_data (m : ℕ) : ContDiff ℝ ∞ (g₀ m) ∧ HasCompactSupport (g₀ m) ∧
      tsupport (g₀ m) ⊆ Q := by
    have hscaled_smooth : ContDiff ℝ ∞ (fun x => b m * ψ x) :=
      contDiff_const.mul hψsmooth
    have hscaled_compact : HasCompactSupport (fun x => b m * ψ x) :=
      hψcompact.mul_left
    have hscaled_support : tsupport (fun x => b m * ψ x) ⊆ Q :=
      (tsupport_mul_subset_right : tsupport (fun x => b m * ψ x) ⊆ tsupport ψ).trans hψcube
    refine ⟨(hgdata m).1.sub hscaled_smooth,
      (hgdata m).2.1.sub hscaled_compact, ?_⟩
    exact (tsupport_sub (g m) (fun x => b m * ψ x)).trans
      (union_subset (hgdata m).2.2 hscaled_support)
  have hg₀mean (m : ℕ) : ∫ x, g₀ m x ∂μ = 0 := by
    have hgintegrable : Integrable (g m) μ := (hfgmem m).integrable (by norm_num)
    have hscaled_integrable : Integrable (fun x => b m * ψ x) μ :=
      ((hψmem.const_mul (b m)).integrable (by norm_num))
    have hfm : ∫ x, f x ∂μ = 0 := by simpa [μ, Q] using hmean
    have hmean_g : ∫ x, g m x ∂μ = b m := by
      calc
        ∫ x, g m x ∂μ = (∫ x, (g m x - f x) ∂μ) + ∫ x, f x ∂μ := by
          rw [integral_sub hgintegrable hfint]
          ring
        _ = b m := by simp [b, hfm]
    change ∫ x, (g m x - b m * ψ x) ∂μ = 0
    rw [integral_sub hgintegrable hscaled_integrable, integral_const_mul,
      hmean_g, hψintQ]
    ring
  have hg₀mem (m : ℕ) : MemLp (g₀ m) 2 μ := by
    exact ((hg₀_data m).1.continuous.memLp_of_hasCompactSupport
      (hg₀_data m).2.1).mono_measure Measure.restrict_le_self
  let g₀Lp : ℕ → Lp ℝ 2 μ := fun m => (hg₀mem m).toLp (g₀ m)
  let ψLp : Lp ℝ 2 μ := hψmem.toLp ψ
  have hcorrected : Tendsto (fun m => gLp m - b m • ψLp) atTop (𝓝 fLp) := by
    have hscaled : Tendsto (fun m => b m • ψLp) atTop (𝓝 0) := by
      have hcont : Continuous (fun a : ℝ => a • ψLp) :=
        continuous_id.smul continuous_const
      have h := (hcont.tendsto (0 : ℝ)).comp hb
      have hseq : (fun m => b m • ψLp) = (fun a : ℝ => a • ψLp) ∘ b := by
        funext m
        rfl
      rw [hseq]
      simpa using h
    simpa only [sub_zero] using hgLp.sub hscaled
  have hg₀Lp_eq (m : ℕ) : g₀Lp m = gLp m - b m • ψLp := by
    apply Lp.ext
    filter_upwards [(hg₀mem m).coeFn_toLp, (hfgmem m).coeFn_toLp,
      hψmem.coeFn_toLp, Lp.coeFn_sub (gLp m) (b m • ψLp),
      Lp.coeFn_smul (b m) ψLp] with x h₀ hg hψ hsub hsmul
    have h₀' : g₀Lp m x = g₀ m x := by simpa [g₀Lp] using h₀
    have hg' : gLp m x = g m x := by simpa [gLp] using hg
    have hψ' : ψLp x = ψ x := by simpa [ψLp] using hψ
    have hsmul' : (b m • ψLp) x = b m * ψLp x := by
      simpa [smul_eq_mul] using hsmul
    rw [h₀', hsub]
    change g₀ m x = gLp m x - (b m • ψLp) x
    rw [hg', hsmul', hψ']
  have hcorrectedDist : Tendsto (fun m => dist (g₀Lp m) fLp) atTop (𝓝 0) := by
    have h := tendsto_iff_dist_tendsto_zero.mp hcorrected
    apply Filter.tendsto_congr' ?_ |>.mpr h
    filter_upwards [] with m
    rw [hg₀Lp_eq m]
  have hconvergence : Tendsto (fun m =>
      (eLpNorm (g₀ m - f) 2 μ).toReal) atTop (𝓝 0) := by
    apply Filter.tendsto_congr' ?_ |>.mpr hcorrectedDist
    filter_upwards [] with m
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [(hg₀mem m).coeFn_toLp, hf.coeFn_toLp] with x h₀ hf
    have h₀' : g₀Lp m x = g₀ m x := by simpa [g₀Lp] using h₀
    have hf' : fLp x = f x := by simpa [fLp] using hf
    change g₀ m x - f x = (g₀Lp m : GKEK.Pos n → ℝ) x - (fLp : GKEK.Pos n → ℝ) x
    rw [h₀', hf']
  have hfinal_data (m : ℕ) : ContDiff ℝ ∞ (g₀ m) ∧ HasCompactSupport (g₀ m) ∧
      tsupport (g₀ m) ⊆ Q ∧ ∫ x, g₀ m x ∂μ = 0 := by
    exact ⟨(hg₀_data m).1, (hg₀_data m).2.1, (hg₀_data m).2.2, hg₀mean m⟩
  refine ⟨g₀, ?_, ?_⟩
  · intro m
    rcases hfinal_data m with ⟨hs, hc, hsup, hm⟩
    refine ⟨hs, hc, hsup, ?_⟩
    simpa [μ, Q] using hm
  · simpa [μ, Q] using hconvergence

private theorem bcBog_weak_derivative_unique {n : ℕ}
    (u v : GKEK.Pos n → GKEK.Pos n)
    (DU DV : Fin n → Fin n → GKEK.Pos n → ℝ)
    (hU : u =ᵐ[volume] v)
    (hDU : ∀ i j, MemLp (DU i j) 2 volume)
    (hDV : ∀ i j, MemLp (DV i j) 2 volume)
    (hderivU : ∀ i j (φ : GKEK.Pos n → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ →
      ∫ x, (u x i) * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
        -∫ x, DU i j x * φ x ∂volume)
    (hderivV : ∀ i j (φ : GKEK.Pos n → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ →
      ∫ x, (v x i) * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
        -∫ x, DV i j x * φ x ∂volume) :
    ∀ i j, DU i j =ᵐ[volume] DV i j := by
  classical
  letI bcBogWeakDerivativeUniqueFactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro i j
  let e : GKEK.Pos n := EuclideanSpace.single j 1
  let dLp : Lp ℝ 2 volume :=
    ((hDU i j).sub (hDV i j)).toLp (DU i j - DV i j)
  have hrep : (dLp : GKEK.Pos n → ℝ) =ᵐ[volume]
      (fun x => DU i j x - DV i j x) := by
    filter_upwards [((hDU i j).sub (hDV i j)).coeFn_toLp] with x hx
    have hx' : dLp x = DU i j x - DV i j x := by simpa [dLp] using hx
    exact hx'
  have hzero (φ : 𝓓((⊤ : TopologicalSpace.Opens (GKEK.Pos n)), ℝ)) :
      ∫ x, φ x • dLp x ∂volume = 0 := by
    let ϕ : GKEK.Pos n → ℝ := φ
    have hϕsmooth : ContDiff ℝ ∞ ϕ := φ.contDiff
    have hϕcompact : HasCompactSupport ϕ := φ.hasCompactSupport
    have hϕmem : MemLp ϕ 2 volume :=
      hϕsmooth.continuous.memLp_of_hasCompactSupport hϕcompact
    have hderivSmooth : ContDiff ℝ ∞ (fun x => fderiv ℝ ϕ x e) := by
      exact ((contDiff_succ_iff_fderiv_apply (f := ϕ) (n := ∞)).mp
        hϕsmooth).2.2 e
    have hderivCompact : HasCompactSupport (fun x => fderiv ℝ ϕ x e) :=
      hϕcompact.fderiv_apply ℝ e
    have hderivMem : MemLp (fun x => fderiv ℝ ϕ x e) 2 volume :=
      hderivSmooth.continuous.memLp_of_hasCompactSupport hderivCompact
    have htest :
        ∫ x, (u x i) * fderiv ℝ ϕ x e ∂volume =
          ∫ x, (v x i) * fderiv ℝ ϕ x e ∂volume := by
      apply integral_congr_ae
      filter_upwards [hU] with x hx
      rw [show (u x) i = (v x) i by rw [hx]]
    have hDUeq : ∫ x, DU i j x * ϕ x ∂volume =
        ∫ x, DV i j x * ϕ x ∂volume := by
      have h1 := hderivU i j ϕ hϕsmooth hϕcompact
      have h2 := hderivV i j ϕ hϕsmooth hϕcompact
      rw [htest] at h1
      linarith
    have hphiDU : Integrable (fun x => ϕ x * DU i j x) volume :=
      hϕmem.integrable_mul (hDU i j)
    have hphiDV : Integrable (fun x => ϕ x * DV i j x) volume :=
      hϕmem.integrable_mul (hDV i j)
    have hprodEq : ∫ x, ϕ x * DU i j x ∂volume =
        ∫ x, ϕ x * DV i j x ∂volume := by
      simpa [mul_comm] using hDUeq
    have hdiff : ∫ x, ϕ x * (DU i j x - DV i j x) ∂volume = 0 := by
      calc
        _ = ∫ x, (ϕ x * DU i j x - ϕ x * DV i j x) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with x
          ring
        _ = _ := integral_sub hphiDU hphiDV
        _ = 0 := by rw [hprodEq]; ring
    calc
      ∫ x, φ x • dLp x ∂volume =
          ∫ x, ϕ x * (DU i j x - DV i j x) ∂volume := by
        apply integral_congr_ae
        filter_upwards [hrep] with x hx
        simp [ϕ, smul_eq_mul, hx]
      _ = 0 := hdiff
  have hdzero : dLp = 0 :=
    MeasureTheory.Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero hzero
  have hdAE : (dLp : GKEK.Pos n → ℝ) =ᵐ[volume] 0 :=
    (MeasureTheory.Lp.eq_zero_iff_ae_eq_zero).mp hdzero
  filter_upwards [hdAE, hrep] with x hz hrep
  have hval : DU i j x - DV i j x = 0 := by
    rw [← hrep]
    exact hz
  linarith

private theorem bcBog_field_sub {n : ℕ}
    (Q : Set (GKEK.Pos n)) (omegaProfile : GKEK.Pos n → ℝ)
    (hωsmooth : ContDiff ℝ ∞ omegaProfile) (hωcompact : HasCompactSupport omegaProfile)
    (f g h : GKEK.Pos n → ℝ) (hsub : h = f - g)
    (hfi : ∀ᵐ x ∂volume,
      IntegrableOn (fun y => f y • bogovskiiKernel omegaProfile hωsmooth hωcompact x y)
        Q volume)
    (hgi : ∀ᵐ x ∂volume,
      IntegrableOn (fun y => g y • bogovskiiKernel omegaProfile hωsmooth hωcompact x y)
        Q volume) :
    bogovskiiField Q omegaProfile hωsmooth hωcompact h =ᵐ[volume]
      fun x => bogovskiiField Q omegaProfile hωsmooth hωcompact f x -
        bogovskiiField Q omegaProfile hωsmooth hωcompact g x := by
  filter_upwards [hfi, hgi] with x hfx hgx
  change (∫ y in Q, h y • bogovskiiKernel omegaProfile hωsmooth hωcompact x y ∂volume) = _
  rw [hsub]
  calc
    ∫ y in Q, (f y - g y) • bogovskiiKernel omegaProfile hωsmooth hωcompact x y ∂volume =
        ∫ y in Q,
          (f y • bogovskiiKernel omegaProfile hωsmooth hωcompact x y -
            g y • bogovskiiKernel omegaProfile hωsmooth hωcompact x y) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [sub_smul]
    _ = (∫ y in Q, f y • bogovskiiKernel omegaProfile hωsmooth hωcompact x y ∂volume) -
        (∫ y in Q, g y • bogovskiiKernel omegaProfile hωsmooth hωcompact x y ∂volume) :=
          integral_sub hfx hgx

private theorem bcBog_eLpNorm_eq_restrict_of_tsupport {n : ℕ}
    (Q : Set (GKEK.Pos n)) (hQmeas : MeasurableSet Q)
    (f : GKEK.Pos n → ℝ) (hfsupport : tsupport f ⊆ Q) (p : ℝ≥0∞) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict Q) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hQmeas.nullMeasurableSet]
  congr 1
  funext x
  by_cases hx : x ∈ Q
  · simp [hx]
  · have hnot : x ∉ tsupport f := fun h => hx (hfsupport h)
    have hfx : f x = 0 := by
      by_contra h
      exact hnot (subset_tsupport f (Function.mem_support.2 h))
    simp [hx, hfx]

private theorem bcBog_unitCube_kernel_L2_bound {n : ℕ} (hn : 0 < n)
    (ψ : GKEK.Pos n → ℝ) (hψsmooth : ContDiff ℝ ∞ ψ)
    (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ Metric.ball (0 : GKEK.Pos n) (1 / 2))
    (hψunit : ∫ x, ψ x ∂volume = 1)
    (f : GKEK.Pos n → ℝ)
    (hf : MemLp f 2 (volume.restrict
      {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2})) :
    MemLp (bogovskiiField {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}
      ψ hψsmooth hψcompact f) 2 volume ∧
    eLpNorm (bogovskiiField {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}
      ψ hψsmooth hψcompact f) 2 volume ≤
      ENNReal.ofReal ((volume (Metric.ball (0 : GKEK.Pos n) 1)).toReal *
        (n : ℝ) ^ ((n : ℝ) / 2 + 1 / 2) *
          sSup (Set.range fun x => ‖ψ x‖)) *
        eLpNorm f 2 (volume.restrict
          {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}) := by
  let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i| < 1 / 2}
  have hQ : Q = {x | ∀ i : Fin n, |x i - (0 : GKEK.Pos n) i| < (1 : ℝ) / 2} := by
    ext x
    simp [Q]
  have hprofile : ψ = fun x : GKEK.Pos n => (1 / 1 : ℝ) ^ n *
      ψ ((1 / 1 : ℝ) • (x - 0)) := by
    funext x
    simp
  have hbounds := bc_bog_kernel_bounds hn (0 : GKEK.Pos n) 1 (by norm_num) Q hQ
    ψ ψ hψsmooth hψcompact hψsupport hψunit hprofile hψsmooth hψcompact hψsupport
    f hf (1 / 2) (by norm_num) (by norm_num)
  rcases hbounds with
    ⟨_, _, _, _, _, _, _, _, _, _, hmem, _, hbound, _, _, _, _, _, _⟩
  refine ⟨?_, ?_⟩
  · simpa [Q] using hmem
  · simpa [Q, div_eq_mul_inv, add_comm, add_left_comm, add_assoc] using hbound

private theorem bcBog_H01Closure_tendsto {n : ℕ}
    (Q : Set (GKEK.Pos n)) (w : ℕ → GKEK.Pos n → GKEK.Pos n)
    (dseq : ℕ → Fin n → Fin n → GKEK.Pos n → ℝ)
    (W : GKEK.Pos n → GKEK.Pos n) (DW : Fin n → Fin n → GKEK.Pos n → ℝ)
    (hclosure : ∀ m, HasH01Closure Q (w m) (dseq m))
    (hw : ∀ i, Tendsto (fun m => eLpNorm (fun x => w m x i - (W x) i)
      2 (volume.restrict Q)) atTop (𝓝 0))
    (hDW : ∀ i j, Tendsto (fun m => eLpNorm (fun x => dseq m i j x - DW i j x)
      2 (volume.restrict Q)) atTop (𝓝 0)) :
    HasH01Closure Q W DW := by
  classical
  letI bcBogH01LimitFactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  choose ψ hdata hfield hderiv using hclosure
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδpos (m : ℕ) : 0 < δ m := by
    dsimp [δ]
    positivity
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hden : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop b)] with m hm
      linarith
    unfold δ
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hden
  have hfieldEvent (m : ℕ) : ∀ᶠ k in atTop, ∀ i : Fin n,
      eLpNorm (fun x => ψ m k i x - w m x i) 2 (volume.restrict Q) <
        ENNReal.ofReal (δ m) := by
    rw [Filter.eventually_all]
    intro i
    exact (hfield m i).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (hδpos m)))
  have hderivEvent (m : ℕ) : ∀ᶠ k in atTop, ∀ i : Fin n, ∀ j : Fin n,
      eLpNorm (fun x => fderiv ℝ (ψ m k i) x (EuclideanSpace.single j 1) -
        dseq m i j x) 2 (volume.restrict Q) < ENNReal.ofReal (δ m) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact (hderiv m i j).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (hδpos m)))
  have hsmallEvent (m : ℕ) : ∀ᶠ k in atTop,
      (∀ i : Fin n,
        eLpNorm (fun x => ψ m k i x - w m x i) 2 (volume.restrict Q) <
          ENNReal.ofReal (δ m)) ∧
      (∀ i : Fin n, ∀ j : Fin n,
        eLpNorm (fun x => fderiv ℝ (ψ m k i) x (EuclideanSpace.single j 1) -
          dseq m i j x) 2 (volume.restrict Q) < ENNReal.ofReal (δ m)) :=
    (hfieldEvent m).and (hderivEvent m)
  let N : ℕ → ℕ := fun m => Classical.choose (Filter.eventually_atTop.1 (hsmallEvent m))
  have hN (m : ℕ) (k : ℕ) (hk : N m ≤ k) :
      (∀ i : Fin n,
        eLpNorm (fun x => ψ m k i x - w m x i) 2 (volume.restrict Q) <
          ENNReal.ofReal (δ m)) ∧
      (∀ i : Fin n, ∀ j : Fin n,
        eLpNorm (fun x => fderiv ℝ (ψ m k i) x (EuclideanSpace.single j 1) -
          dseq m i j x) 2 (volume.restrict Q) < ENNReal.ofReal (δ m)) :=
    Classical.choose_spec (Filter.eventually_atTop.1 (hsmallEvent m)) k hk
  let k : ℕ → ℕ := fun m => m + N m
  let ψdiag : ℕ → Fin n → GKEK.Pos n → ℝ := fun m => ψ m (k m)
  have hsmallField (m : ℕ) (i : Fin n) :
      eLpNorm (fun x => ψdiag m i x - w m x i) 2 (volume.restrict Q) <
        ENNReal.ofReal (δ m) := (hN m (k m) (by dsimp [k]; omega)).1 i
  have hsmallDeriv (m : ℕ) (i j : Fin n) :
      eLpNorm (fun x => fderiv ℝ (ψdiag m i) x (EuclideanSpace.single j 1) -
        dseq m i j x) 2 (volume.restrict Q) < ENNReal.ofReal (δ m) :=
    (hN m (k m) (by dsimp [k]; omega)).2 i j
  have hδENN : Tendsto (fun m => ENNReal.ofReal (δ m)) atTop (𝓝 0) :=
    by simpa using ENNReal.tendsto_ofReal hδ
  refine ⟨ψdiag, ?_, ?_, ?_⟩
  · intro m i
    exact hdata m (k m) i
  · intro i
    have hupper : Tendsto (fun m => ENNReal.ofReal (δ m) +
        eLpNorm (fun x => w m x i - (W x) i) 2 (volume.restrict Q)) atTop (𝓝 0) := by
      simpa using hδENN.add (hw i)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro m
      exact bot_le
    · intro m
      have hsplit : (fun x => ψdiag m i x - (W x) i) =
          fun x => (ψdiag m i x - w m x i) + (w m x i - (W x) i) := by
        funext x
        ring
      calc
        eLpNorm (fun x => ψdiag m i x - (W x) i) 2 (volume.restrict Q) ≤
            eLpNorm (fun x => ψdiag m i x - w m x i) 2 (volume.restrict Q) +
              eLpNorm (fun x => w m x i - (W x) i) 2 (volume.restrict Q) := by
          rw [hsplit]
          exact eLpNorm_add_le (p := (2 : ℝ≥0∞)) (by norm_num)
        _ ≤ ENNReal.ofReal (δ m) +
            eLpNorm (fun x => w m x i - (W x) i) 2 (volume.restrict Q) :=
          add_le_add (le_of_lt (hsmallField m i)) le_rfl
  · intro i j
    have hupper : Tendsto (fun m => ENNReal.ofReal (δ m) +
        eLpNorm (fun x => dseq m i j x - DW i j x) 2 (volume.restrict Q)) atTop
        (𝓝 0) := by simpa using hδENN.add (hDW i j)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro m
      exact bot_le
    · intro m
      have hsplit : (fun x => fderiv ℝ (ψdiag m i) x (EuclideanSpace.single j 1) -
          DW i j x) = fun x =>
            (fderiv ℝ (ψdiag m i) x (EuclideanSpace.single j 1) - dseq m i j x) +
              (dseq m i j x - DW i j x) := by
        funext x
        ring
      calc
        eLpNorm (fun x => fderiv ℝ (ψdiag m i) x (EuclideanSpace.single j 1) -
            DW i j x) 2 (volume.restrict Q) ≤
            eLpNorm (fun x => fderiv ℝ (ψdiag m i) x (EuclideanSpace.single j 1) -
              dseq m i j x) 2 (volume.restrict Q) +
                eLpNorm (fun x => dseq m i j x - DW i j x) 2 (volume.restrict Q) := by
          rw [hsplit]
          exact eLpNorm_add_le (p := (2 : ℝ≥0∞)) (by norm_num)
        _ ≤ ENNReal.ofReal (δ m) +
            eLpNorm (fun x => dseq m i j x - DW i j x) 2 (volume.restrict Q) :=
          add_le_add (le_of_lt (hsmallDeriv m i j)) le_rfl

private theorem bcBog_pair_tendsto_integral_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (fLim g : α → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hfLim : MemLp fLim 2 μ)
    (hg : MemLp g 2 μ)
    (hconv : Tendsto (fun n => eLpNorm (f n - fLim) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop
      (𝓝 (∫ x, fLim x * g x ∂μ)) := by
  letI bcBogPairContinuityFactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI bcBogPairContinuityLpInner : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    MeasureTheory.L2.innerProductSpace (α := α) (E := ℝ) (μ := μ)
  let u : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  let uLim : Lp ℝ 2 μ := hfLim.toLp fLim
  have hu : Tendsto u atTop (𝓝 uLim) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf fLim hfLim).2 hconv
  have hpair : Tendsto (fun n => (u n, hg.toLp g)) atTop
      (𝓝 (uLim, hg.toLp g)) := by
    simpa only [nhds_prod_eq] using hu.prodMk (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => hg.toLp g) atTop (𝓝 (hg.toLp g)))
  have hinner : Tendsto (fun n => ⟪u n, hg.toLp g⟫_ℝ) atTop
      (𝓝 ⟪uLim, hg.toLp g⟫_ℝ) :=
    (continuous_inner.tendsto (uLim, hg.toLp g)).comp hpair
  have hterm (n : ℕ) : ⟪u n, hg.toLp g⟫_ℝ = ∫ x, f n x * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [u, hfx, hgx, mul_comm]
  have htermLim : ⟪uLim, hg.toLp g⟫_ℝ = ∫ x, fLim x * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfLim.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [uLim, hfx, hgx, mul_comm]
  simpa only [hterm, htermLim] using hinner

private theorem bcBog_pos_coord_le_norm {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (i : ι) : |v i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg ‖v k‖)).2
  have hcoord : ‖v i‖ ^ 2 ≤ ∑ k : ι, ‖v k‖ ^ 2 :=
    Finset.single_le_sum (s := Finset.univ) (fun k hk => sq_nonneg ‖v k‖)
      (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using hcoord

private theorem bcBog_unitCube_L2_extension {n : ℕ} (hn : 0 < n)
    (ψ : GKEK.Pos n → ℝ) (hψsmooth : ContDiff ℝ ∞ ψ)
    (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ Metric.ball (0 : GKEK.Pos n) (1 / 2))
    (hψunit : ∫ x, ψ x ∂volume = 1)
    (f : GKEK.Pos n → ℝ)
    (hf : MemLp f 2 (volume.restrict
      {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}))
    (hmean : ∫ x in {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2},
      f x ∂volume = 0) :
    ∃ DW : Fin n → Fin n → GKEK.Pos n → ℝ,
      (∀ i j, MemLp (DW i j) 2 volume) ∧
      (∀ i j (phi : GKEK.Pos n → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
        ∫ x, (bogovskiiField {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}
          ψ hψsmooth hψcompact f x i) *
          fderiv ℝ phi x (EuclideanSpace.single j 1) ∂volume =
          -∫ x, DW i j x * phi x ∂volume) ∧
      HasH01Closure {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}
        (bogovskiiField {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}
          ψ hψsmooth hψcompact f) DW ∧
      eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2))
        2 volume ≤ ENNReal.ofReal (bogovskiiC2 ψ) * eLpNorm f 2
          (volume.restrict {x : GKEK.Pos n | ∀ i : Fin n, |x i| < 1 / 2}) := by
  classical
  letI bcBogUnitCubeL2FactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i| < 1 / 2}
  have hQopen : IsOpen Q := by
    have hEq : Q = ⋂ i : Fin n, {x : GKEK.Pos n | |x i| < 1 / 2} := by
      ext x
      simp [Q]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))))
        continuous_const
  have hQ : MeasurableSet Q := hQopen.measurableSet
  have hQbounded : Q ⊆ Metric.closedBall 0 ((n : ℝ) + 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    calc
      (∑ i : Fin n, ‖x i‖ ^ 2) ≤ ∑ i : Fin n, (1 / 2 : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hxi := hx i
        have hbound : ‖x i‖ ≤ (1 / 2 : ℝ) := by
          rw [Real.norm_eq_abs]
          exact le_of_lt hxi
        have hprod := mul_nonneg (sub_nonneg.mpr hbound)
          (show 0 ≤ (1 / 2 : ℝ) + ‖x i‖ by positivity)
        nlinarith [hprod]
      _ = (n : ℝ) / 4 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      _ ≤ ((n : ℝ) + 1) ^ 2 := by
        have hnreal : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hcast : (n : ℝ) = n := by rfl
        rw [← hcast]
        nlinarith [sq_nonneg (n : ℝ)]
  have hQfinite : volume Q < ⊤ :=
    (measure_mono hQbounded).trans_lt (isCompact_closedBall (0 : GKEK.Pos n)
      ((n : ℝ) + 1)).measure_lt_top
  letI bcBogUnitCubeL2FiniteQ : IsFiniteMeasure (volume.restrict Q) := by
    refine ⟨?_⟩
    simpa [Measure.restrict_apply_univ] using hQfinite
  have hQformula : Q = {x | ∀ i : Fin n,
      |x i - (0 : GKEK.Pos n) i| < (1 : ℝ) / 2} := by
    ext x
    simp [Q]
  obtain ⟨g, hgpair⟩ := bc_bog_meanZero_smooth_approximation
    ψ hψsmooth hψcompact hψsupport hψunit f hf hmean
  rcases hgpair with ⟨gdata, hgconv⟩
  have hgdata (m : ℕ) : ContDiff ℝ ∞ (g m) ∧ HasCompactSupport (g m) ∧
      tsupport (g m) ⊆ Q ∧ ∫ x in Q, g m x ∂volume = 0 := by
    simpa [Q] using gdata m
  have hgmem (m : ℕ) : MemLp (g m) 2 volume :=
    (hgdata m).1.continuous.memLp_of_hasCompactSupport (hgdata m).2.1
  have hgmemQ (m : ℕ) : MemLp (g m) 2 (volume.restrict Q) :=
    (hgmem m).mono_measure Measure.restrict_le_self
  have herrorMem (m : ℕ) : MemLp (fun x => g m x - f x) 2 (volume.restrict Q) :=
    (hgmemQ m).sub hf
  have herrorFinite (m : ℕ) : eLpNorm (fun x => g m x - f x) 2
      (volume.restrict Q) ≠ ⊤ := (herrorMem m).eLpNorm_ne_top
  have hconvEN : Tendsto (fun m => eLpNorm (fun x => g m x - f x) 2
      (volume.restrict Q)) atTop (𝓝 0) := by
    have hconvReal' : Tendsto (fun m =>
        (eLpNorm (fun x => g m x - f x) 2 (volume.restrict Q)).toReal)
        atTop (𝓝 0) := by
      convert hgconv using 1
    exact (ENNReal.tendsto_toReal_iff herrorFinite ENNReal.zero_ne_top).mp hconvReal'
  let fLp : Lp ℝ 2 (volume.restrict Q) := hf.toLp f
  let gLp : ℕ → Lp ℝ 2 (volume.restrict Q) := fun m => (hgmemQ m).toLp (g m)
  have hgLpTendsto : Tendsto gLp atTop (𝓝 fLp) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hgmemQ f hf).2
    exact hconvEN
  choose D hDmem hDderiv hDclosure hDgrad using fun m =>
    bc_bog_smooth_data_limit hn ψ hψsmooth hψcompact hψsupport hψunit
      (g m) (hgdata m).1 (hgdata m).2.1 (hgdata m).2.2.1 (hgdata m).2.2.2
  let U : ℕ → GKEK.Pos n → GKEK.Pos n := fun m => bogovskiiField Q ψ
    hψsmooth hψcompact (g m)
  let W : GKEK.Pos n → GKEK.Pos n := bogovskiiField Q ψ hψsmooth hψcompact f
  have hKfield (v : GKEK.Pos n → ℝ) (hv : MemLp v 2 (volume.restrict Q)) :=
      bcBog_unitCube_kernel_L2_bound hn ψ hψsmooth hψcompact hψsupport hψunit v hv
  have hUmem (m : ℕ) : MemLp (U m) 2 volume := by
    simpa [U, Q] using (hKfield (g m) (hgmemQ m)).1
  have hWmem : MemLp W 2 volume := by
    simpa [W, Q] using (hKfield f hf).1
  have hkernelInt (v : GKEK.Pos n → ℝ) (hv : MemLp v 2 (volume.restrict Q)) :
      ∀ᵐ x ∂volume, IntegrableOn (fun y => v y •
        bogovskiiKernel ψ hψsmooth hψcompact x y) Q volume :=
    bc_bog_kernel_bounds_integrable_ae hn (0 : GKEK.Pos n) 1 (by norm_num)
      Q hQformula ψ hψsmooth hψcompact hψsupport v hv
  have hUcoordMem (m : ℕ) (i : Fin n) : MemLp (fun x => U m x i) 2 volume := by
    exact (hUmem m).continuousLinearMap_comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
  have hWcoordMem (i : Fin n) : MemLp (fun x => W x i) 2 volume :=
    hWmem.continuousLinearMap_comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
  let T := EuclideanSpace ℝ (Fin n × Fin n)
  let V : ℕ → GKEK.Pos n → T := fun m x => WithLp.toLp 2
    (fun ij => D m ij.1 ij.2 x)
  have hVmem (m : ℕ) : MemLp (V m) 2 volume := by
    rw [MeasureTheory.memLp_piLp_iff]
    intro ij
    simpa [V] using hDmem m ij.1 ij.2
  let Vlp : ℕ → Lp T 2 volume := fun m => (hVmem m).toLp (V m)
  have hVnorm (m : ℕ) (x : GKEK.Pos n) : ‖V m x‖ =
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (D m i j x) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [V, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  have hC2 : 0 ≤ bogovskiiC2 ψ := Real.sqrt_nonneg _
  have hgradRealBound (m : ℕ) :
      ‖Vlp m‖ ≤ bogovskiiC2 ψ * ‖gLp m‖ := by
    have hvec : eLpNorm (fun x => ‖V m x‖) 2 volume =
        eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
          (D m i j x) ^ 2)) 2 volume := by
      apply eLpNorm_congr_ae
      exact Filter.Eventually.of_forall (hVnorm m)
    have hgrad := hDgrad m
    have hRfinite : ENNReal.ofReal (bogovskiiC2 ψ) * eLpNorm (g m) 2 volume < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hgmem m).eLpNorm_lt_top
    have hle := ENNReal.toReal_mono hRfinite.ne (by
      calc
        eLpNorm (fun x => ‖V m x‖) 2 volume =
            eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
              (D m i j x) ^ 2)) 2 volume := hvec
        _ ≤ ENNReal.ofReal (bogovskiiC2 ψ) * eLpNorm (g m) 2 volume := hgrad)
    have hleft : (eLpNorm (fun x => ‖V m x‖) 2 volume).toReal = ‖Vlp m‖ := by
      calc
        _ = (eLpNorm (V m) 2 volume).toReal := by
          rw [← eLpNorm_norm (V m) (hVmem m).aestronglyMeasurable]
        _ = ‖(hVmem m).toLp (V m)‖ := (MeasureTheory.Lp.norm_toLp _ _).symm
        _ = ‖Vlp m‖ := by rfl
    have hgmNorm : (eLpNorm (g m) 2 (volume.restrict Q)).toReal = ‖gLp m‖ := by
      rw [← MeasureTheory.Lp.norm_toLp]
    have hgmGlobal : eLpNorm (g m) 2 volume =
        eLpNorm (g m) 2 (volume.restrict Q) :=
      bcBog_eLpNorm_eq_restrict_of_tsupport Q hQ (g m) (hgdata m).2.2.1 2
    calc
      ‖Vlp m‖ = (eLpNorm (fun x => ‖V m x‖) 2 volume).toReal := hleft.symm
      _ ≤ (ENNReal.ofReal (bogovskiiC2 ψ) * eLpNorm (g m) 2 volume).toReal := hle
      _ = bogovskiiC2 ψ * ‖gLp m‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC2, hgmGlobal, hgmNorm]
  have hVlpCauchy : CauchySeq Vlp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (bogovskiiC2 ψ + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgLpTendsto δ hδ
    refine ⟨N, ?_⟩
    intro m hm k hk
    let h : GKEK.Pos n → ℝ := fun x => g m x - g k x
    have hhdata : ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ Q := by
      refine ⟨(hgdata m).1.sub (hgdata k).1,
        (hgdata m).2.1.sub (hgdata k).2.1, ?_⟩
      calc
        tsupport h ⊆ tsupport (g m) ∪ tsupport (g k) := tsupport_sub ..
        _ ⊆ Q := Set.union_subset (hgdata m).2.2.1 (hgdata k).2.2.1
    have hhmean : ∫ x in Q, h x ∂volume = 0 := by
      rw [show h = fun x => g m x - g k x by rfl,
        integral_sub ((hgmemQ m).integrable (by norm_num))
          ((hgmemQ k).integrable (by norm_num)),
        (hgdata m).2.2.2, (hgdata k).2.2.2]
      ring
    have hhres := bc_bog_smooth_data_limit hn ψ hψsmooth hψcompact hψsupport hψunit
      h hhdata.1 hhdata.2.1 hhdata.2.2 hhmean
    rcases hhres with ⟨Dh, hDhmem, hDhderiv, _, hDhbound⟩
    have hK_m := hKfield (g m) (hgmemQ m)
    have hK_k := hKfield (g k) (hgmemQ k)
    have hFieldEq := bcBog_field_sub Q ψ hψsmooth hψcompact (g m) (g k) h rfl
      (hkernelInt (g m) (hgmemQ m)) (hkernelInt (g k) (hgmemQ k))
    have hDdiffWeak (i j : Fin n) (phi : GKEK.Pos n → ℝ)
        (hphi : ContDiff ℝ ∞ phi) (hphic : HasCompactSupport phi) :
        ∫ x, (U m x i - U k x i) * fderiv ℝ phi x (EuclideanSpace.single j 1) ∂volume =
          -∫ x, (D m i j x - D k i j x) * phi x ∂volume := by
      let dphi : GKEK.Pos n → ℝ := fun x => fderiv ℝ phi x (EuclideanSpace.single j 1)
      have hphiMem : MemLp phi 2 volume :=
        hphi.continuous.memLp_of_hasCompactSupport hphic
      have hdphiSmooth : ContDiff ℝ ∞ dphi := by
        change ContDiff ℝ ∞ (fun x => fderiv ℝ phi x (EuclideanSpace.single j 1))
        exact ((contDiff_succ_iff_fderiv_apply (f := phi) (n := ∞)).mp hphi).2.2 _
      have hdphiCompact : HasCompactSupport dphi := hphic.fderiv_apply ℝ _
      have hdphiMem : MemLp dphi 2 volume :=
        hdphiSmooth.continuous.memLp_of_hasCompactSupport hdphiCompact
      have huInt : Integrable (fun x => U m x i * dphi x) volume :=
        (hUcoordMem m i).integrable_mul hdphiMem
      have hvInt : Integrable (fun x => U k x i * dphi x) volume :=
        (hUcoordMem k i).integrable_mul hdphiMem
      have hDmint : Integrable (fun x => D m i j x * phi x) volume :=
        (hDmem m i j).integrable_mul hphiMem
      have hDkint : Integrable (fun x => D k i j x * phi x) volume :=
        (hDmem k i j).integrable_mul hphiMem
      have hDdiffInt : ∫ x, (D m i j x - D k i j x) * phi x ∂volume =
          ∫ x, D m i j x * phi x ∂volume - ∫ x, D k i j x * phi x ∂volume := by
        calc
          _ = ∫ x, (D m i j x * phi x - D k i j x * phi x) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          _ = _ := integral_sub hDmint hDkint
      have hleft : ∫ x, (U m x i - U k x i) * dphi x ∂volume =
          ∫ x, U m x i * dphi x ∂volume - ∫ x, U k x i * dphi x ∂volume := by
        calc
          _ = ∫ x, (U m x i * dphi x - U k x i * dphi x) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          _ = _ := integral_sub huInt hvInt
      rw [hleft, hDderiv m i j phi hphi hphic, hDderiv k i j phi hphi hphic]
      rw [hDdiffInt]
      ring
    have hDunique := bcBog_weak_derivative_unique
      (bogovskiiField Q ψ hψsmooth hψcompact h) (fun x => U m x - U k x)
      Dh (fun i j x => D m i j x - D k i j x) hFieldEq hDhmem
      (fun i j => (hDmem m i j).sub (hDmem k i j)) hDhderiv hDdiffWeak
    have hDae : ∀ᵐ x ∂volume, ∀ i j : Fin n,
        Dh i j x = D m i j x - D k i j x := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      exact hDunique i j
    have hVdiffEq : (fun x => V m x - V k x) =ᵐ[volume]
        fun x => WithLp.toLp 2 (fun ij : Fin n × Fin n => Dh ij.1 ij.2 x) := by
      filter_upwards [hDae] with x hx
      ext ij
      change D m ij.1 ij.2 x - D k ij.1 ij.2 x = _
      simpa using (hx ij.1 ij.2).symm
    have hVdiffNorm : eLpNorm (fun x => ‖V m x - V k x‖) 2 volume =
        eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (Dh i j x) ^ 2))
          2 volume := by
      apply eLpNorm_congr_ae
      filter_upwards [hVdiffEq] with x hx
      rw [hx, EuclideanSpace.norm_eq]
      simp [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
    have hhhGlobal : eLpNorm h 2 volume = eLpNorm h 2 (volume.restrict Q) :=
      bcBog_eLpNorm_eq_restrict_of_tsupport Q hQ h hhdata.2.2 2
    have hhglobalMem : MemLp h 2 volume := (hgmem m).sub (hgmem k)
    have hhfinite : ENNReal.ofReal (bogovskiiC2 ψ) * eLpNorm h 2 volume < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hhglobalMem.eLpNorm_lt_top
    have hDlimBound := ENNReal.toReal_mono hhfinite.ne
      (by
        calc
          eLpNorm (fun x => ‖V m x - V k x‖) 2 volume =
              eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
                (Dh i j x) ^ 2)) 2 volume := hVdiffNorm
          _ ≤ ENNReal.ofReal (bogovskiiC2 ψ) * eLpNorm h 2 volume := hDhbound)
    have hdistEq : dist (Vlp m) (Vlp k) =
        (eLpNorm (fun x => ‖V m x - V k x‖) 2 volume).toReal := by
      rw [MeasureTheory.Lp.dist_def]
      congr 1
      have hdiffMem : MemLp (fun x => V m x - V k x) 2 volume :=
        (hVmem m).sub (hVmem k)
      calc
        eLpNorm (fun x => (Vlp m : Lp T 2 volume) x - Vlp k x) 2 volume =
            eLpNorm (fun x => V m x - V k x) 2 volume := by
          apply eLpNorm_congr_ae
          filter_upwards [(hVmem m).coeFn_toLp, (hVmem k).coeFn_toLp] with x hm hk
          simp [Vlp, hm, hk]
        _ = eLpNorm (fun x => ‖V m x - V k x‖) 2 volume :=
          (eLpNorm_norm _ hdiffMem.aestronglyMeasurable).symm
    have hinputDist : dist (gLp m) (gLp k) =
        (eLpNorm h 2 (volume.restrict Q)).toReal := by
      rw [MeasureTheory.Lp.dist_def]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [(hgmemQ m).coeFn_toLp, (hgmemQ k).coeFn_toLp] with x hm hk
      simp [gLp, h, hm, hk]
    have hboundDist : dist (Vlp m) (Vlp k) ≤
        bogovskiiC2 ψ * dist (gLp m) (gLp k) := by
      rw [hdistEq, hinputDist]
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC2, hhhGlobal] using hDlimBound
    have htriangle : dist (gLp m) (gLp k) ≤
        dist (gLp m) fLp + dist fLp (gLp k) := dist_triangle _ _ _
    have hsmallm : dist (gLp m) fLp < δ := hN m hm
    have hsmallk : dist (gLp k) fLp < δ := hN k hk
    have hsmallk' : dist fLp (gLp k) < δ := by simpa [dist_comm] using hsmallk
    have hcalc : bogovskiiC2 ψ * (δ + δ) < ε := by
      dsimp [δ]
      have hden : 0 < 4 * (bogovskiiC2 ψ + 1) := by positivity
      field_simp
      nlinarith [hε, hC2]
    calc
      dist (Vlp m) (Vlp k) ≤ bogovskiiC2 ψ * dist (gLp m) (gLp k) := hboundDist
      _ ≤ bogovskiiC2 ψ * (δ + δ) := by
        apply mul_le_mul_of_nonneg_left _ hC2
        exact le_trans htriangle (add_le_add (le_of_lt hsmallm) (le_of_lt hsmallk'))
      _ < ε := hcalc
  obtain ⟨Vlim, hVtendsto⟩ := cauchySeq_tendsto_of_complete hVlpCauchy
  let VlimFun : GKEK.Pos n → T := fun x => (Vlim : GKEK.Pos n → T) x
  have hVlimMem : MemLp VlimFun 2 volume := MeasureTheory.Lp.memLp Vlim
  let DW : Fin n → Fin n → GKEK.Pos n → ℝ := fun i j x =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n => ℝ) (i, j)) (VlimFun x)
  have hDWmem (i j : Fin n) : MemLp (DW i j) 2 volume := by
    let L : T →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n => ℝ) (i, j)
    change MemLp (fun x => L (VlimFun x)) 2 volume
    exact hVlimMem.continuousLinearMap_comp L
  have hVlimLp : (hVlimMem.toLp VlimFun) = Vlim := by
    apply Lp.ext
    filter_upwards [hVlimMem.coeFn_toLp] with x hx
    exact hx
  have hVseqTendsto : Tendsto (fun m => eLpNorm (V m - VlimFun) 2 volume)
      atTop (𝓝 0) := by
    have hVtendsto' : Tendsto (fun m => (hVmem m).toLp (V m)) atTop
        (𝓝 ((hVlimMem).toLp VlimFun)) := by
      simpa only [Vlp, hVlimLp] using hVtendsto
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' V hVmem VlimFun hVlimMem).1
      hVtendsto'
    simpa only [hVlimLp] using h
  have hDWtendsto (i j : Fin n) :
      Tendsto (fun m => eLpNorm (fun x => D m i j x - DW i j x) 2 volume)
        atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hVseqTendsto
    · intro m
      exact bot_le
    · intro m
      have hscalarMem : MemLp (fun x => D m i j x - DW i j x) 2 volume :=
        (hDmem m i j).sub (hDWmem i j)
      have hvecMem : MemLp (fun x => V m x - VlimFun x) 2 volume :=
        (hVmem m).sub hVlimMem
      calc
        eLpNorm (fun x => D m i j x - DW i j x) 2 volume ≤
            eLpNorm (fun x => ‖V m x - VlimFun x‖) 2 volume := by
          apply eLpNorm_mono_ae_real hscalarMem.aestronglyMeasurable
          filter_upwards [] with x
          change |(V m x - VlimFun x) (i, j)| ≤ ‖V m x - VlimFun x‖
          exact bcBog_pos_coord_le_norm (V m x - VlimFun x) (i, j)
        _ = eLpNorm (fun x => V m x - VlimFun x) 2 volume :=
          eLpNorm_norm _ hvecMem.aestronglyMeasurable

  let Xlp : ℕ → Lp (GKEK.Pos n) 2 volume := fun m => (hUmem m).toLp (U m)
  let Xlim : Lp (GKEK.Pos n) 2 volume := hWmem.toLp W
  let K : ℝ := (volume (Metric.ball (0 : GKEK.Pos n) 1)).toReal *
    (n : ℝ) ^ ((n : ℝ) / 2 + 1 / 2) * sSup (Set.range fun x => ‖ψ x‖)
  have hprodTendsto : Tendsto (fun m => ENNReal.ofReal K *
      eLpNorm (fun x => g m x - f x) 2 (volume.restrict Q)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hconvEN (Or.inr ENNReal.ofReal_ne_top)
  have hprodFinite (m : ℕ) : ENNReal.ofReal K *
      eLpNorm (fun x => g m x - f x) 2 (volume.restrict Q) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (herrorMem m).eLpNorm_lt_top
  have hprodReal : Tendsto (fun m =>
      (ENNReal.ofReal K * eLpNorm (fun x => g m x - f x) 2
        (volume.restrict Q)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_iff (fun m => (hprodFinite m).ne)
      ENNReal.zero_ne_top).mpr hprodTendsto
  have hfieldBound (m : ℕ) : dist (Xlp m) Xlim ≤
      (ENNReal.ofReal K * eLpNorm (fun x => g m x - f x) 2
        (volume.restrict Q)).toReal := by
    let err : GKEK.Pos n → ℝ := fun x => g m x - f x
    have herr : MemLp err 2 (volume.restrict Q) := (hgmemQ m).sub hf
    have hfieldEq := bcBog_field_sub Q ψ hψsmooth hψcompact (g m) f err rfl
      (hkernelInt (g m) (hgmemQ m)) (hkernelInt f hf)
    have hbound : eLpNorm (fun x => U m x - W x) 2 volume ≤
        ENNReal.ofReal K * eLpNorm err 2 (volume.restrict Q) := by
      calc
        _ = eLpNorm (bogovskiiField Q ψ hψsmooth hψcompact err) 2 volume := by
          apply eLpNorm_congr_ae
          exact hfieldEq.symm
        _ ≤ _ := by simpa [K, Q] using (hKfield err herr).2
    have hdist : dist (Xlp m) Xlim =
        (eLpNorm (fun x => U m x - W x) 2 volume).toReal := by
      rw [MeasureTheory.Lp.dist_def]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [(hUmem m).coeFn_toLp, hWmem.coeFn_toLp] with x hu hw
      simp [Xlp, Xlim, hu, hw]
    rw [hdist]
    exact ENNReal.toReal_mono (hprodFinite m).ne hbound
  have hXdist : Tendsto (fun m => dist (Xlp m) Xlim) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprodReal
    · exact fun m => dist_nonneg
    · exact hfieldBound
  have hXtendsto : Tendsto Xlp atTop (𝓝 Xlim) :=
    tendsto_iff_dist_tendsto_zero.mpr hXdist
  have hXEN : Tendsto (fun m => eLpNorm (U m - W) 2 volume) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hUmem W hWmem).1 hXtendsto
  have hcoordGlobalTendsto (i : Fin n) : Tendsto
      (fun m => eLpNorm (fun x => U m x i - W x i) 2 volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hXEN
    · exact fun _ => bot_le
    · intro m
      calc
        eLpNorm (fun x => U m x i - W x i) 2 volume ≤
            eLpNorm (fun x => ‖U m x - W x‖) 2 volume := by
          apply eLpNorm_mono_ae_real ((hUcoordMem m i).sub (hWcoordMem i)).aestronglyMeasurable
          filter_upwards [] with x
          exact bcBog_pos_coord_le_norm (U m x - W x) i
        _ = eLpNorm (U m - W) 2 volume :=
          eLpNorm_norm (U m - W) ((hUmem m).sub hWmem).aestronglyMeasurable
  have hcoordTendsto (i : Fin n) : Tendsto
      (fun m => eLpNorm (fun x => U m x i - W x i) 2 (volume.restrict Q))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcoordGlobalTendsto i)
    · exact fun _ => bot_le
    · intro m
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hweak (i j : Fin n) (phi : GKEK.Pos n → ℝ)
      (hphi : ContDiff ℝ ∞ phi) (hphic : HasCompactSupport phi) :
      ∫ x, W x i * fderiv ℝ phi x (EuclideanSpace.single j 1) ∂volume =
        -∫ x, DW i j x * phi x ∂volume := by
    let dphi : GKEK.Pos n → ℝ := fun x => fderiv ℝ phi x (EuclideanSpace.single j 1)
    have hphiMem : MemLp phi 2 volume := hphi.continuous.memLp_of_hasCompactSupport hphic
    have hdphiSmooth : ContDiff ℝ ∞ dphi := by
      change ContDiff ℝ ∞ (fun x => fderiv ℝ phi x (EuclideanSpace.single j 1))
      exact ((contDiff_succ_iff_fderiv_apply (f := phi) (n := ∞)).mp hphi).2.2 _
    have hdphiMem : MemLp dphi 2 volume :=
      hdphiSmooth.continuous.memLp_of_hasCompactSupport (hphic.fderiv_apply ℝ _)
    have hleft := bcBog_pair_tendsto_integral_mul (fun m x => U m x i)
      (fun x => W x i) dphi (fun m => hUcoordMem m i) (hWcoordMem i) hdphiMem
      (hcoordGlobalTendsto i)
    have hright := bcBog_pair_tendsto_integral_mul (fun m x => D m i j x)
      (DW i j) phi (fun m => hDmem m i j) (hDWmem i j) hphiMem (hDWtendsto i j)
    have hleft' : Tendsto (fun m => -∫ x, D m i j x * phi x ∂volume) atTop
        (𝓝 (∫ x, W x i * dphi x ∂volume)) := by
      apply Filter.Tendsto.congr' ?_ hleft
      filter_upwards [] with m
      exact hDderiv m i j phi hphi hphic
    have hright' := hright.neg
    have hEq := tendsto_nhds_unique hleft' hright'
    simpa [dphi] using hEq
  have hDWrestricted (i j : Fin n) : Tendsto
      (fun m => eLpNorm (fun x => D m i j x - DW i j x) 2 (volume.restrict Q))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hDWtendsto i j)
    · exact fun _ => bot_le
    · intro m
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hclosure : HasH01Closure Q W DW :=
    bcBog_H01Closure_tendsto Q U D W DW hDclosure hcoordTendsto hDWrestricted
  have hgradLimit : ‖Vlim‖ ≤ bogovskiiC2 ψ * ‖fLp‖ :=
    le_of_tendsto_of_tendsto'
      ((continuous_norm.tendsto Vlim).comp hVtendsto)
      (tendsto_const_nhds.mul ((continuous_norm.tendsto fLp).comp hgLpTendsto))
      hgradRealBound
  have hVlimNorm (x : GKEK.Pos n) : ‖VlimFun x‖ =
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [DW, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  have hscalarEq : eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
      (DW i j x) ^ 2)) 2 volume = eLpNorm (fun x => ‖VlimFun x‖) 2 volume := by
    apply eLpNorm_congr_ae
    exact Filter.Eventually.of_forall fun x => (hVlimNorm x).symm
  have hscalarFinite : eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
      (DW i j x) ^ 2)) 2 volume ≠ ⊤ := by
    rw [hscalarEq]
    exact hVlimMem.norm.eLpNorm_ne_top
  have hfLpNorm : (eLpNorm f 2 (volume.restrict Q)).toReal = ‖fLp‖ := by
    calc
      _ = ‖hf.toLp f‖ := (MeasureTheory.Lp.norm_toLp f hf).symm
      _ = ‖fLp‖ := by rfl
  have hVlimLpNorm : (eLpNorm VlimFun 2 volume).toReal = ‖Vlim‖ := by
    calc
      _ = ‖hVlimMem.toLp VlimFun‖ := (MeasureTheory.Lp.norm_toLp VlimFun hVlimMem).symm
      _ = ‖Vlim‖ := by rw [hVlimLp]
  have hgradFinite : ENNReal.ofReal (bogovskiiC2 ψ) *
      eLpNorm f 2 (volume.restrict Q) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
  have hgradReal : (eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
      (DW i j x) ^ 2)) 2 volume).toReal ≤
        (ENNReal.ofReal (bogovskiiC2 ψ) * eLpNorm f 2 (volume.restrict Q)).toReal := by
    calc
      _ = (eLpNorm (fun x => ‖VlimFun x‖) 2 volume).toReal := by rw [hscalarEq]
      _ = ‖Vlim‖ := by
        calc
          _ = (eLpNorm VlimFun 2 volume).toReal := by
            rw [eLpNorm_norm VlimFun hVlimMem.aestronglyMeasurable]
          _ = ‖Vlim‖ := hVlimLpNorm
      _ ≤ bogovskiiC2 ψ * ‖fLp‖ := hgradLimit
      _ = (ENNReal.ofReal (bogovskiiC2 ψ) * eLpNorm f 2
          (volume.restrict Q)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC2, hfLpNorm]
  have hgradRestricted : eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
      (DW i j x) ^ 2)) 2 volume ≤
        ENNReal.ofReal (bogovskiiC2 ψ) * eLpNorm f 2 (volume.restrict Q) :=
    (ENNReal.toReal_le_toReal hscalarFinite hgradFinite.ne).1 hgradReal
  exact ⟨DW, hDWmem, hweak, hclosure, hgradRestricted⟩

private theorem bcBog_affine_memLp {n : ℕ} (c : GKEK.Pos n) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (Q₁ Q : Set (GKEK.Pos n))
    (hmap : Set.MapsTo (fun X : GKEK.Pos n => c + ℓ • X) Q₁ Q)
    (f : GKEK.Pos n → ℝ) (hf : MemLp f 2 (volume.restrict Q)) :
    AEStronglyMeasurable (fun X => f (c + ℓ • X)) (volume.restrict Q₁) := by
  have hscale : QuasiMeasurePreserving (fun X : GKEK.Pos n => ℓ • X) volume volume :=
    MeasureTheory.Measure.quasiMeasurePreserving_smul (μ := volume) hℓ.ne'
  have hadd : QuasiMeasurePreserving (fun X : GKEK.Pos n => c + X) volume volume :=
    quasiMeasurePreserving_add_left volume c
  have hedge : QuasiMeasurePreserving (fun X : GKEK.Pos n => c + ℓ • X) volume volume := by
    convert hadd.comp hscale using 1
    funext X
    simp
  exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving (hedge.restrict hmap)

private theorem bcBog_affine_cube_integral {n : ℕ} (c : GKEK.Pos n) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (g : GKEK.Pos n → ℝ) :
    ∫ x in {x | ∀ i : Fin n, |x i - c i| < ℓ / 2}, g x ∂volume =
      (ℓ ^ n) * (∫ X in {X : GKEK.Pos n | ∀ i : Fin n, |X i| < 1 / 2},
        g (c + ℓ • X) ∂volume) := by
  let Q₁ : Set (GKEK.Pos n) := {X | ∀ i : Fin n, |X i| < 1 / 2}
  let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i - c i| < ℓ / 2}
  let E : GKEK.Pos n ≃ₗᵢ[ℝ] GKEK.Pos n := LinearIsometryEquiv.refl ℝ _
  let edge : GKEK.Pos n → GKEK.Pos n := fun X => c + E (ℓ • X)
  change (∫ x in Q, g x ∂volume) = ℓ ^ n *
    (∫ X in Q₁, g (edge X) ∂volume)
  have hQ₁open : IsOpen Q₁ := by
    have hEq : Q₁ = ⋂ i : Fin n, {X : GKEK.Pos n | |X i| < 1 / 2} := by
      ext X
      simp [Q₁]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))))
        continuous_const
  have hQ₁meas : MeasurableSet Q₁ := hQ₁open.measurableSet
  have hmem (X : GKEK.Pos n) : edge X ∈ Q ↔ X ∈ Q₁ := by
    constructor
    · intro hx i
      have hcoordEq : (edge X).ofLp i - c.ofLp i = ℓ * X.ofLp i := by
        simp [edge, E]
      have hcoord : |ℓ * X i| < ℓ / 2 := by
        rw [← hcoordEq]
        exact hx i
      rw [abs_mul, abs_of_pos hℓ] at hcoord
      exact (mul_lt_mul_iff_of_pos_left hℓ).mp (by simpa [div_eq_mul_inv] using hcoord)
    · intro hX i
      have hi := hX i
      have hmul : ℓ * |X i| < ℓ * (1 / 2 : ℝ) :=
        (mul_lt_mul_iff_of_pos_left hℓ).mpr hi
      have hcoord : |ℓ * X i| < ℓ / 2 := by
        simpa [abs_mul, abs_of_pos hℓ, div_eq_mul_inv] using hmul
      have hcoordEq : (edge X).ofLp i - c.ofLp i = ℓ * X.ofLp i := by
        simp [edge, E]
      rw [hcoordEq]
      exact hcoord
  have himage : edge '' Q₁ = Q := by
    ext x
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact (hmem X).2 hX
    · intro hx
      let X : GKEK.Pos n := ℓ⁻¹ • (x - c)
      have hX : X ∈ Q₁ := by
        intro i
        have hi := hx i
        have hscaled : |ℓ⁻¹ * (x - c) i| < 1 / 2 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hℓ)]
          calc
            ℓ⁻¹ * |(x - c) i| = |(x - c) i| / ℓ := by
              rw [div_eq_mul_inv]
              ring
            _ < 1 / 2 := (div_lt_iff₀ hℓ).2 (by
              have hi' : |(x - c) i| < ℓ * (1 / 2 : ℝ) := by
                simpa [sub_apply, div_eq_mul_inv] using hi
              simpa [mul_comm] using hi')
        simpa [X, smul_eq_mul] using hscaled
      refine ⟨X, hX, ?_⟩
      change c + E (ℓ • (ℓ⁻¹ • (x - c))) = x
      calc
        c + E (ℓ • (ℓ⁻¹ • (x - c))) = c + ℓ • E (ℓ⁻¹ • (x - c)) := by rw [map_smul]
        _ = c + ℓ • (ℓ⁻¹ • (x - c)) := by simp [E]
        _ = x := by rw [smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]; abel
  have hderiv : ∀ X ∈ Q₁, HasFDerivWithinAt edge (ℓ • E.toContinuousLinearMap) Q₁ X := by
    intro X hX
    have hscale : HasFDerivAt (fun X : GKEK.Pos n => ℓ • X)
        (ℓ • ContinuousLinearMap.id ℝ (GKEK.Pos n)) X :=
      (hasFDerivAt_id X).const_smul ℓ
    have hcomp := E.toContinuousLinearMap.hasFDerivAt.comp X hscale
    have hlin : E.toContinuousLinearMap.comp
        (ℓ • ContinuousLinearMap.id ℝ (GKEK.Pos n)) = ℓ • E.toContinuousLinearMap := by
      ext x
      simp
    have hAt : HasFDerivAt edge (ℓ • E.toContinuousLinearMap) X := by
      change HasFDerivAt (fun X => c + E (ℓ • X)) (ℓ • E.toContinuousLinearMap) X
      simpa [hlin, ContinuousLinearMap.comp_apply] using hcomp.const_add c
    exact hAt.hasFDerivWithinAt
  have hinj : InjOn edge Q₁ := by
    intro X hX Y hY hXY
    have hlin := congrArg (fun z => E.symm (z - c)) hXY
    have hsmul : ℓ • X = ℓ • Y := by simpa [edge] using hlin
    apply_fun fun z : GKEK.Pos n => ℓ⁻¹ • z at hsmul
    simpa [smul_smul, hℓ.ne'] using hsmul
  rw [← himage]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hQ₁meas hderiv hinj g]
  have hdet (X : GKEK.Pos n) : |(ℓ • E.toContinuousLinearMap).det| = ℓ ^ n := by
    rw [← LinearMap.normDet_eq_abs_det]
    change (ℓ • E.toLinearMap).normDet = ℓ ^ n
    rw [LinearMap.normDet_smul]
    have hE : E.toLinearMap.normDet = 1 := E.toLinearIsometry.normDet_eq_one
    rw [hE]
    simp [abs_of_pos hℓ]
  calc
    ∫ X in Q₁, |(ℓ • E.toContinuousLinearMap).det| • g (edge X) ∂volume =
        ∫ X in Q₁, ℓ ^ n • g (edge X) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with X
          rw [hdet X]
    _ = ℓ ^ n * ∫ X in Q₁, g (edge X) ∂volume := by
      simp only [smul_eq_mul, integral_const_mul]
    _ = _ := by simp [Q₁, edge, E]

/-- (the Bogovskii right inverse on a cube.) The Bogovskii field is the mean-zero right inverse of
divergence on every translated cube, with the source's fixed profile constants and conditional
bounded-data estimate. -/
theorem bc_bogovskii_theorem {n : ℕ} (hn : 1 ≤ n)
    (θ : GKEK.Pos n → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθcompact : HasCompactSupport θ)
    (hsupp : tsupport θ ⊆ Metric.ball (0 : GKEK.Pos n) 1)
    (hint : ∫ x, θ x ∂volume = 1) :
    let ψ := bogovskiiUnitProfile θ
    let A := bogovskiiA ψ
    let C₂ := bogovskiiC2 ψ
    ∀ c : GKEK.Pos n, ∀ ℓ : ℝ, 0 < ℓ →
      let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i - c i| < ℓ / 2}
      let omegaFun : GKEK.Pos n → ℝ := fun x =>
        (ℓ / 2) ^ (-(n : ℝ)) * θ ((ℓ / 2)⁻¹ • (x - c))
      ∃ (hωsmooth : ContDiff ℝ ∞ omegaFun)
          (hωcompact : HasCompactSupport omegaFun),
        tsupport omegaFun ⊆ Metric.ball c (ℓ / 2) ∧
        ∫ x, omegaFun x ∂volume = 1 ∧
        (∀ f : GKEK.Pos n → ℝ, MemLp f 2 (volume.restrict Q) →
          (∫ x in Q, f x ∂volume = 0) →
          (∀ᵐ x ∂volume, IntegrableOn
            (fun y => f y • bogovskiiKernel omegaFun hωsmooth hωcompact x y) Q volume) ∧
          let W := bogovskiiField Q omegaFun hωsmooth hωcompact f
          ∃ DW : Fin n → Fin n → GKEK.Pos n → ℝ,
            HasH01Closure Q W DW ∧
            MemLp W 2 (volume.restrict Q) ∧
            (∀ i j, MemLp (DW i j) 2 (volume.restrict Q)) ∧
            (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
              -∫ x, inner ℝ (W x) (gradient φ x) ∂volume =
                ∫ x in Q, f x * φ x ∂volume) ∧
            (∀ x ∉ closure Q, W x = 0) ∧
            (eLpNorm (fun x => ‖W x‖) 2 (volume.restrict Q)).toReal ≤
              A * ℓ * (eLpNorm f 2 (volume.restrict Q)).toReal ∧
            (eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
              (DW i j x) ^ 2)) 2 (volume.restrict Q)).toReal ≤
              C₂ * (eLpNorm f 2 (volume.restrict Q)).toReal ∧
            (ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Q →
              HasCompactSupport W ∧ tsupport W ⊆ interior Q)) ∧
        ∀ f, MemLp f (⊤ : ℝ≥0∞) (volume.restrict Q) →
          (∫ x in Q, f x ∂volume = 0) →
          let W := bogovskiiField Q omegaFun hωsmooth hωcompact f
          MemLp W (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
          (eLpNorm (fun x => ‖W x‖) (⊤ : ℝ≥0∞)
            (volume.restrict Q)).toReal ≤
            A * ℓ * (eLpNorm f (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal := by
  classical
  intro ψ A C₂ c ℓ hℓ Q omegaFun
  let Q₁ : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i| < 1 / 2}
  let edgeMap : GKEK.Pos n → GKEK.Pos n := fun X => c + ℓ • X
  have hnpos : 0 < n := by omega
  have hψprops := bcBog_unitProfile_properties θ hθ hθcompact hsupp hint
  rcases hψprops with ⟨hψsmooth, hψcompact, hψsupport, hψunit⟩
  have hscaled := bcBog_scaledProfile_properties c ℓ hℓ θ ψ hθ hθcompact hsupp
    hint rfl omegaFun rfl
  rcases hscaled with ⟨hωsmooth, hωcompact, hωsupport, hprofile', hωunit⟩
  have hAeq : A = (volume (Metric.ball (0 : GKEK.Pos n) 1)).toReal *
      (n : ℝ) ^ ((n : ℝ) / 2 + 1 / 2) *
        sSup (Set.range fun x => ‖ψ x‖) := by
    have hrange : Set.range (fun x : GKEK.Pos n => |ψ x|) =
        Set.range (fun x => ‖ψ x‖) := by
      ext r
      simp [Real.norm_eq_abs]
    have hexp : ((n : ℝ) + 1) / 2 = (n : ℝ) / 2 + 1 / 2 := by ring
    dsimp [A, bogovskiiA]
    rw [hrange, hexp]
  have hAnonneg : 0 ≤ A := by
    rw [hAeq]
    apply mul_nonneg
    · apply mul_nonneg
      · exact ENNReal.toReal_nonneg
      · positivity
    · exact Real.sSup_nonneg (by intro x hx; rcases hx with ⟨y, rfl⟩; positivity)
  have hωformula : omegaFun = fun x => (2 / ℓ) ^ n * θ ((2 / ℓ) • (x - c)) := by
    funext x
    dsimp [omegaFun]
    have hbase : (ℓ / 2) ^ (-(n : ℝ)) = (2 / ℓ) ^ n := by
      have hinv : (ℓ / 2)⁻¹ = 2 / ℓ := by field_simp [hℓ.ne']
      rw [Real.rpow_neg_eq_inv_rpow, hinv, Real.rpow_natCast]
    have hinv : (ℓ / 2)⁻¹ = 2 / ℓ := by field_simp
    rw [hbase, hinv]
  have hψformula : ψ = fun x => (2 : ℝ) ^ n * θ (2 • x) := by
    change bogovskiiUnitProfile θ = fun x => (2 : ℝ) ^ n * θ (2 • x)
    funext x
    simp [bogovskiiUnitProfile]
    rw [← ofNat_smul_eq_nsmul (R := ℝ) (M := GKEK.Pos n) 2 x]
  refine ⟨hωsmooth, hωcompact, hωsupport, hωunit, ?_, ?_⟩
  · intro f hf hmean
    let F : GKEK.Pos n → ℝ := fun X => f (edgeMap X)
    let E : GKEK.Pos n ≃ₗᵢ[ℝ] GKEK.Pos n := LinearIsometryEquiv.refl ℝ _
    have hRes := bc_bog_unit_cube_rescaling hnpos c ℓ hℓ E θ hθ hθcompact hsupp
      hint omegaFun ψ hωformula hψformula hωsmooth hωcompact hψsmooth hψcompact f hf
      (1 / 2) (by norm_num) (by norm_num)
    dsimp only at hRes
    rcases hRes with ⟨_, hFieldRescale, _, _, hDataScale, hRescale⟩
    have hEsym (x : GKEK.Pos n) : E.symm x = x := by
      simp [E, LinearIsometryEquiv.symm, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    have hQres : {x : GKEK.Pos n | ∀ i : Fin n,
        |(E.symm x).ofLp i - (E.symm c).ofLp i| < ℓ / 2} = Q := by
      ext x
      simp [Q, hEsym]
    have hQresRaw : {x : GKEK.Pos n | ∀ i : Fin n,
        |(E.symm (x - c)).ofLp i| < ℓ / 2} = Q := by
      ext x
      simp [Q, hEsym]
    have hDataScale' : eLpNorm f 2 (volume.restrict Q) =
        ENNReal.ofReal (ℓ ^ ((n : ℝ) / 2)) * eLpNorm F 2 (volume.restrict Q₁) := by
      simpa [hQres, E, edgeMap, Q₁, F] using hDataScale
    have hFsm : AEStronglyMeasurable F (volume.restrict Q₁) :=
      bcBog_affine_memLp c ℓ hℓ Q₁ Q (by
        intro X hX i
        have heq : (c + ℓ • X).ofLp i - c.ofLp i = ℓ * X.ofLp i := by simp
        rw [heq, abs_mul, abs_of_pos hℓ]
        exact mul_lt_mul_of_pos_left (by simpa [div_eq_mul_inv] using hX i) hℓ) f hf
    have hFfinite : eLpNorm F 2 (volume.restrict Q₁) < ⊤ := by
      by_contra hnot
      have htop : eLpNorm F 2 (volume.restrict Q₁) = ⊤ :=
        not_lt_top_iff.mp hnot
      have hfactor : ENNReal.ofReal (ℓ ^ ((n : ℝ) / 2)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hℓ _)).ne'
      simp [htop, hfactor] at hDataScale'
      exact hf.eLpNorm_ne_top hDataScale'
    have hFmem : MemLp F 2 (volume.restrict Q₁) := memLp_iff.mpr hFfinite
    have hmeanChange := bcBog_affine_cube_integral c ℓ hℓ f
    rw [hmean] at hmeanChange
    have hFmean : ∫ X in Q₁, F X ∂volume = 0 := by
      have hprod : ℓ ^ n * (∫ X in Q₁, F X ∂volume) = 0 := by
        simpa [Q₁, F, edgeMap] using hmeanChange.symm
      exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hℓ.ne')
    obtain ⟨D, hDmem, hDweak, hDclosure, hDgrad⟩ :=
      bcBog_unitCube_L2_extension hnpos ψ hψsmooth hψcompact hψsupport hψunit
        F hFmem hFmean
    let W : GKEK.Pos n → GKEK.Pos n := bogovskiiField Q omegaFun hωsmooth hωcompact f
    let DW : Fin n → Fin n → GKEK.Pos n → ℝ := fun i j x =>
      D i j (ℓ⁻¹ • (x - c))
    let U₁ : GKEK.Pos n → GKEK.Pos n := bogovskiiField Q₁ ψ hψsmooth hψcompact F
    let W₁ : GKEK.Pos n → GKEK.Pos n := fun X => ℓ⁻¹ • E.symm (W (edgeMap X))
    let DW₁ : Fin n → Fin n → GKEK.Pos n → ℝ := fun i j X =>
      ∑ a : Fin n, (E (EuclideanSpace.single i 1)) a *
        ∑ b : Fin n, DW a b (edgeMap X) * (E (EuclideanSpace.single j 1)) b
    have hUnitInt := bc_bog_kernel_bounds_integrable_ae hnpos (0 : GKEK.Pos n) 1
      (by norm_num) Q₁ (by ext x; simp [Q₁]) ψ hψsmooth hψcompact hψsupport F hFmem
    have hW1eq : W₁ =ᵐ[volume] U₁ := by
      filter_upwards [hUnitInt] with X hIntX
      have hseg := (hFieldRescale X).2 hIntX
      have hseg' : E.symm (W (edgeMap X)) = ℓ • U₁ X := by
        simpa [U₁, W, hQres, Q₁, edgeMap, E, F] using hseg
      dsimp [W₁, E]
      rw [hseg']
      simp [smul_smul, hℓ.ne']
    have hDW1eq (i j : Fin n) (X : GKEK.Pos n) : DW₁ i j X = D i j X := by
      simp [DW₁, DW, edgeMap, E, PiLp.single_apply, smul_smul, hℓ.ne']
    have hUnitMem (i : Fin n) :
        MemLp (fun X => W₁ X i) 2 volume := by
      have hUmem : MemLp U₁ 2 volume :=
        (bcBog_unitCube_kernel_L2_bound hnpos ψ hψsmooth hψcompact hψsupport hψunit
          F hFmem).1
      have hcoord := hUmem.continuousLinearMap_comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
      have hcoordEq : (fun X => W₁ X i) =ᵐ[volume] fun X => U₁ X i := by
        filter_upwards [hW1eq] with X hX
        exact congrArg (fun v : GKEK.Pos n => v i) hX
      exact (memLp_congr_ae hcoordEq).2 hcoord
    have hUnitAmbient :
        (∀ i, MemLp (fun X => W₁ X i) (2 : ℝ≥0∞) volume) ∧
        (∀ i j, MemLp (DW₁ i j) (2 : ℝ≥0∞) volume) ∧
        (∀ i j (φ : GKEK.Pos n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ X, W₁ X i * fderiv ℝ φ X (EuclideanSpace.single j 1) ∂volume =
            -∫ X, DW₁ i j X * φ X ∂volume) := by
      refine ⟨hUnitMem, ?_, ?_⟩
      · intro i j
        have hfun : DW₁ i j = D i j := funext (hDW1eq i j)
        rw [hfun]
        exact hDmem i j
      · intro i j φ hφ hφc
        have h := hDweak i j φ hφ hφc
        have hleft : (fun X => W₁ X i * fderiv ℝ φ X (EuclideanSpace.single j 1)) =ᵐ[volume]
            fun X => U₁ X i *
              fderiv ℝ φ X (EuclideanSpace.single j 1) := by
          filter_upwards [hW1eq] with X hX
          exact congrArg (fun v : GKEK.Pos n => v i *
            fderiv ℝ φ X (EuclideanSpace.single j 1)) hX
        have hright : (fun X => DW₁ i j X * φ X) =ᵐ[volume]
            fun X => D i j X * φ X := by
          filter_upwards [] with X
          rw [hDW1eq]
        calc
          ∫ X, W₁ X i * fderiv ℝ φ X (EuclideanSpace.single j 1) ∂volume =
              ∫ X, U₁ X i * fderiv ℝ φ X (EuclideanSpace.single j 1) ∂volume :=
            integral_congr_ae hleft
          _ = -∫ X, D i j X * φ X ∂volume := h
          _ = -∫ X, DW₁ i j X * φ X ∂volume := by
            rw [integral_congr_ae hright]
    rcases hRescale W DW with ⟨hClosureEquiv, _, hAmbientEquiv, _, hGradScale, _⟩
    have hUnitClosure : HasH01Closure Q₁ W₁ DW₁ := by
      rcases hDclosure with ⟨seq, hseq, hfield, hderiv⟩
      have hW1eqQ : W₁ =ᵐ[volume.restrict Q₁] U₁ :=
        hW1eq.restrict
      refine ⟨seq, hseq, ?_, ?_⟩
      · intro i
        apply Filter.Tendsto.congr' ?_ (hfield i)
        filter_upwards [] with m
        apply eLpNorm_congr_ae
        filter_upwards [hW1eqQ] with X hX
        have hxcoord : (U₁ X).ofLp i = (W₁ X).ofLp i :=
          (congrArg (fun z : GKEK.Pos n => z.ofLp i) hX).symm
        rw [← hxcoord]
      · intro i j
        apply Filter.Tendsto.congr' ?_ (hderiv i j)
        filter_upwards [] with m
        apply eLpNorm_congr_ae
        filter_upwards [] with X
        simp [hDW1eq]
    have hClosure : HasH01Closure Q W DW := by
      simpa only [hQresRaw] using hClosureEquiv.mpr hUnitClosure
    have hAmbient :
        (∀ i, MemLp (fun x => W x i) (2 : ℝ≥0∞) volume) ∧
        (∀ i j, MemLp (DW i j) (2 : ℝ≥0∞) volume) ∧
        (∀ i j (φ : GKEK.Pos n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ x, W x i * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
            -∫ x, DW i j x * φ x ∂volume) := hAmbientEquiv.mpr hUnitAmbient
    have hUnitDerivMem : ∀ i j, MemLp (D i j) 2 volume := hDmem
    have hRestrictedDeriv (i j : Fin n) : MemLp (DW i j) 2 (volume.restrict Q) :=
      (hAmbient.2.1 i j).mono_measure Measure.restrict_le_self
    have hweakMain (φ : GKEK.Pos n → ℝ) (hφ : ContDiff ℝ ∞ φ)
        (hφc : HasCompactSupport φ) :
        -∫ x, inner ℝ (W x) (gradient φ x) ∂volume = ∫ x in Q, f x * φ x ∂volume := by
      have hdiv := bc_bog_divergence hnpos c ℓ hℓ Q rfl omegaFun hωsmooth hωcompact
        hωsupport hωunit f hf φ hφ hφc
      rw [hmean] at hdiv
      simpa [W] using hdiv
    have hOutside : ∀ x ∉ closure Q, W x = 0 := by
      have hSupport := bc_bog_kernel_bounds_field_support c ℓ (1 / 2)
        (by norm_num) Q rfl omegaFun hωsmooth hωcompact hωsupport f
      intro x hx
      by_contra hne
      have hts : x ∈ tsupport W := subset_tsupport W hne
      exact hx (hSupport.1 hts)
    have hKernel := bc_bog_kernel_bounds hnpos c ℓ hℓ Q rfl ψ omegaFun
      hψsmooth hψcompact hψsupport hψunit hprofile' hωsmooth hωcompact hωsupport f hf
      (1 / 2) (by norm_num) (by norm_num)
    dsimp only at hKernel
    rcases hKernel with ⟨_, _, _, _, _, _, _, hIntegrable, hSupport, _, hWmem,
      _, hWbound, _, _, hWinfBound, hcompactBound, _, _⟩
    have hWboundA : eLpNorm W 2 volume ≤
        ENNReal.ofReal (A * ℓ) * eLpNorm f 2 (volume.restrict Q) := by
      simpa [hAeq, Real.norm_eq_abs, mul_assoc] using hWbound
    have hWrestricted : MemLp W 2 (volume.restrict Q) :=
      hWmem.mono_measure Measure.restrict_le_self
    have hW2bound : eLpNorm (fun x => ‖W x‖) 2 (volume.restrict Q) ≤
        ENNReal.ofReal (A * ℓ) * eLpNorm f 2 (volume.restrict Q) := by
      calc
        _ ≤ eLpNorm (fun x => ‖W x‖) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm W 2 volume := eLpNorm_norm W hWmem.aestronglyMeasurable
        _ ≤ _ := hWboundA
    have hW2rhsFinite : ENNReal.ofReal (A * ℓ) *
        eLpNorm f 2 (volume.restrict Q) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
    have hW2real : (eLpNorm (fun x => ‖W x‖) 2 (volume.restrict Q)).toReal ≤
        A * ℓ * (eLpNorm f 2 (volume.restrict Q)).toReal := by
      have hcoeff : 0 ≤ A * ℓ := mul_nonneg hAnonneg hℓ.le
      have hR := ENNReal.toReal_mono hW2rhsFinite.ne hW2bound
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff, mul_assoc] using hR
    have hGradFinite : eLpNorm
        (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2))
        2 (volume.restrict Q) < ⊤ := by
      have hmem : MemLp (fun x => WithLp.toLp 2 (fun ij : Fin n × Fin n => DW ij.1 ij.2 x))
          2 (volume.restrict Q) := by
        rw [MeasureTheory.memLp_piLp_iff]
        intro ij
        exact hRestrictedDeriv ij.1 ij.2
      have hnormEq : eLpNorm
          (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2))
          2 (volume.restrict Q) =
          eLpNorm (fun x => ‖WithLp.toLp 2
            (fun ij : Fin n × Fin n => DW ij.1 ij.2 x)‖) 2 (volume.restrict Q) := by
        apply eLpNorm_congr_ae
        filter_upwards [] with x
        rw [EuclideanSpace.norm_eq]
        simp [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
      rw [hnormEq]
      exact hmem.norm.eLpNorm_lt_top
    have hGradBound : eLpNorm
        (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2))
        2 (volume.restrict Q) ≤
          ENNReal.ofReal C₂ * eLpNorm f 2 (volume.restrict Q) := by
      have hscale := hGradScale
      have hgrad := hDgrad
      have hdata := hDataScale
      have hscaledBound :
          eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2))
            2 volume ≤ ENNReal.ofReal C₂ * eLpNorm f 2 (volume.restrict Q) := by
        have hnormD : eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
            (D i j x) ^ 2)) 2 volume ≤
            ENNReal.ofReal C₂ * eLpNorm F 2 (volume.restrict Q₁) := hDgrad
        have hinput := hDataScale'
        have hunitNormEq : eLpNorm
            (fun X => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW₁ i j X) ^ 2))
            2 volume = eLpNorm
              (fun X => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (D i j X) ^ 2))
              2 volume := by
          apply eLpNorm_congr_ae
          filter_upwards [] with X
          congr 1
          simp [hDW1eq]
        have hGradScale' : eLpNorm
            (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2))
            2 volume = ENNReal.ofReal (ℓ ^ ((n : ℝ) / 2)) *
              eLpNorm (fun X => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
                (D i j X) ^ 2)) 2 volume := by
          calc
            _ = ENNReal.ofReal (ℓ ^ ((n : ℝ) / 2)) *
                eLpNorm (fun X => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
                  (DW₁ i j X) ^ 2)) 2 volume := hGradScale
            _ = _ := by rw [hunitNormEq]
        calc
          _ = ENNReal.ofReal (ℓ ^ ((n : ℝ) / 2)) *
              eLpNorm (fun X => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
                (D i j X) ^ 2)) 2 volume := hGradScale'
          _ ≤ ENNReal.ofReal (ℓ ^ ((n : ℝ) / 2)) *
              (ENNReal.ofReal C₂ * eLpNorm F 2 (volume.restrict Q₁)) := by
            gcongr
          _ = ENNReal.ofReal C₂ * eLpNorm f 2 (volume.restrict Q) := by
            calc
              _ = ENNReal.ofReal C₂ *
                    (ENNReal.ofReal (ℓ ^ ((n : ℝ) / 2)) *
                      eLpNorm F 2 (volume.restrict Q₁)) := by ac_rfl
              _ = _ := by rw [← hDataScale']
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hscaledBound
    have hGradRhsFinite : ENNReal.ofReal C₂ * eLpNorm f 2 (volume.restrict Q) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
    have hGradReal := ENNReal.toReal_mono hGradRhsFinite.ne hGradBound
    have hC₂nonneg : 0 ≤ C₂ := Real.sqrt_nonneg _
    have hGradReal' :
        (eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2))
          2 (volume.restrict Q)).toReal ≤ C₂ * (eLpNorm f 2 (volume.restrict Q)).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₂nonneg, mul_assoc] using hGradReal
    have hOpenQ : IsOpen Q := by
      have hEq : Q = ⋂ i : Fin n, {x : GKEK.Pos n | |x i - c i| < ℓ / 2} := by
        ext x
        simp [Q]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_abs.comp
          (((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))).sub
            continuous_const)) continuous_const
    have hCompactConclusion : ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Q →
        HasCompactSupport W ∧ tsupport W ⊆ interior Q := by
      intro hfsmooth hfcompact hfsupport
      have hc := hcompactBound ⟨hfcompact, hfsupport⟩
      exact ⟨hc.1, by simpa [hOpenQ.interior_eq] using hc.2.1⟩
    exact ⟨hIntegrable, DW, hClosure, hWrestricted, hRestrictedDeriv, hweakMain, hOutside,
      hW2real, hGradReal', hCompactConclusion⟩
  · intro f hf hmean
    let W : GKEK.Pos n → GKEK.Pos n := bogovskiiField Q omegaFun hωsmooth hωcompact f
    have hFiniteQ : volume Q < ⊤ := by
      have hQbounded : Q ⊆ Metric.closedBall c ((n : ℝ) * (ℓ + 1)) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_eq_norm]
        rw [EuclideanSpace.norm_eq]
        refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
        calc
          (∑ i : Fin n, ‖(x - c) i‖ ^ 2) ≤
              ∑ i : Fin n, (ℓ / 2 : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            have hcoord : |x i - c i| < ℓ / 2 := hx i
            have hbound : ‖(x - c) i‖ ≤ ℓ / 2 := by
              simpa [Real.norm_eq_abs] using hcoord.le
            nlinarith [mul_nonneg (sub_nonneg.mpr hbound)
              (add_nonneg (by positivity : 0 ≤ ℓ / 2) (norm_nonneg ((x - c) i)))]
          _ = (n : ℝ) * (ℓ / 2) ^ 2 := by simp
          _ ≤ ((n : ℝ) * (ℓ + 1)) ^ 2 := by
            have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
            have hℓ' : 0 ≤ ℓ := hℓ.le
            nlinarith [sq_nonneg ((n : ℝ) - 1), sq_nonneg ℓ]
      exact (measure_mono hQbounded).trans_lt
        (isCompact_closedBall c ((n : ℝ) * (ℓ + 1))).measure_lt_top
    letI instBcBogFiniteCube : IsFiniteMeasure (volume.restrict Q) := by
      refine ⟨?_⟩
      simpa [Measure.restrict_apply_univ] using hFiniteQ
    have hf2 : MemLp f 2 (volume.restrict Q) := hf.mono_exponent (by norm_num)
    have hKernel := bc_bog_kernel_bounds hnpos c ℓ hℓ Q rfl ψ omegaFun
      hψsmooth hψcompact hψsupport hψunit hprofile' hωsmooth hωcompact hωsupport f hf2
      (1 / 2) (by norm_num) (by norm_num)
    dsimp only at hKernel
    rcases hKernel with ⟨_, _, _, _, _, _, _, _, _, _, hWmem, _, _, _, _, hWinfBound, _, _, _⟩
    have hWinfBoundA : eLpNorm W (⊤ : ℝ≥0∞) volume ≤
        ENNReal.ofReal (A * ℓ) * eLpNorm f (⊤ : ℝ≥0∞) (volume.restrict Q) := by
      simpa [hAeq, Real.norm_eq_abs, mul_assoc] using hWinfBound
    have hInfRhsFinite : ENNReal.ofReal (A * ℓ) *
        eLpNorm f (⊤ : ℝ≥0∞) (volume.restrict Q) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
    have hWtopGlobal : MemLp W (⊤ : ℝ≥0∞) volume :=
      memLp_iff.mpr (lt_of_le_of_lt hWinfBoundA hInfRhsFinite)
    have hWtop : MemLp W (⊤ : ℝ≥0∞) (volume.restrict Q) :=
      hWtopGlobal.mono_measure Measure.restrict_le_self
    have hInfBound : eLpNorm (fun x => ‖W x‖) (⊤ : ℝ≥0∞)
        (volume.restrict Q) ≤ ENNReal.ofReal (A * ℓ) *
          eLpNorm f (⊤ : ℝ≥0∞) (volume.restrict Q) := by
      calc
        _ ≤ eLpNorm (fun x => ‖W x‖) (⊤ : ℝ≥0∞) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm W (⊤ : ℝ≥0∞) volume :=
          eLpNorm_norm W hWtopGlobal.aestronglyMeasurable
        _ ≤ _ := hWinfBoundA
    have hInfReal := ENNReal.toReal_mono hInfRhsFinite.ne hInfBound
    have hcoeff : 0 ≤ A * ℓ := mul_nonneg hAnonneg hℓ.le
    have hInfReal' : (eLpNorm (fun x => ‖W x‖) (⊤ : ℝ≥0∞)
        (volume.restrict Q)).toReal ≤
          A * ℓ * (eLpNorm f (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff, mul_assoc] using hInfReal
    exact ⟨hWtop, hInfReal'⟩

end GKEK.Internal.Wells
