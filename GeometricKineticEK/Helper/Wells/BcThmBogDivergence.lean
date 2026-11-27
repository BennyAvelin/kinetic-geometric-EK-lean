/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcThmBogKernelBounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Distributional divergence of the Bogovskii field
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

private def bcBogDivergenceUnitProfile {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (omegaProfile : GKEK.Pos d → ℝ) : GKEK.Pos d → ℝ :=
  fun x => ℓ ^ d * omegaProfile (c + ℓ • x)

private theorem bcBogDivergenceUnitProfile_properties {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (hω_unit : ∫ x, omegaProfile x ∂volume = 1) :
    ContDiff ℝ ∞ (bcBogDivergenceUnitProfile c ℓ omegaProfile) ∧
      HasCompactSupport (bcBogDivergenceUnitProfile c ℓ omegaProfile) ∧
      tsupport (bcBogDivergenceUnitProfile c ℓ omegaProfile) ⊆
        Metric.ball (0 : GKEK.Pos d) (1 / 2) ∧
      ∫ x, bcBogDivergenceUnitProfile c ℓ omegaProfile x ∂volume = 1 ∧
      omegaProfile = fun x => (1 / ℓ) ^ d *
        bcBogDivergenceUnitProfile c ℓ omegaProfile ((1 / ℓ) • (x - c)) := by
  let e : GKEK.Pos d ≃ₜ GKEK.Pos d :=
    (Homeomorph.smulOfNeZero ℓ hℓ.ne').trans (Homeomorph.addLeft c)
  have he_apply (x : GKEK.Pos d) : e x = c + ℓ • x := rfl
  have he_smooth : ContDiff ℝ ∞ (fun x : GKEK.Pos d => c + ℓ • x) := by
    fun_prop
  have hcomp_smooth : ContDiff ℝ ∞ (fun x : GKEK.Pos d => omegaProfile (c + ℓ • x)) :=
    hω_smooth.comp he_smooth
  have hprof_smooth : ContDiff ℝ ∞ (bcBogDivergenceUnitProfile c ℓ omegaProfile) := by
    change ContDiff ℝ ∞ (fun x => (ℓ ^ d) * omegaProfile (c + ℓ • x))
    exact contDiff_const.mul hcomp_smooth
  have hprof_compact : HasCompactSupport (bcBogDivergenceUnitProfile c ℓ omegaProfile) := by
    change HasCompactSupport (fun x => (ℓ ^ d) * omegaProfile (e x))
    exact HasCompactSupport.mul_left (hω_compact.comp_homeomorph e)
  have hts_comp : tsupport (bcBogDivergenceUnitProfile c ℓ omegaProfile) ⊆
      tsupport (fun x : GKEK.Pos d => omegaProfile (c + ℓ • x)) := by
    apply tsupport_comp_subset (g := fun r : ℝ => (ℓ ^ d) * r) (f := fun x =>
      omegaProfile (c + ℓ • x))
    simp
  have hts_eq : tsupport (fun x : GKEK.Pos d => omegaProfile (c + ℓ • x)) =
      (fun x => c + ℓ • x) ⁻¹' tsupport omegaProfile := by
    have he_fun : (fun x : GKEK.Pos d => c + ℓ • x) = e :=
      funext fun x => (he_apply x).symm
    rw [he_fun]
    exact tsupport_comp_eq_preimage omegaProfile e
  have hprof_support : tsupport (bcBogDivergenceUnitProfile c ℓ omegaProfile) ⊆
      Metric.ball (0 : GKEK.Pos d) (1 / 2) := by
    intro x hx
    have hx' : c + ℓ • x ∈ tsupport omegaProfile := by
      have := hts_eq ▸ hts_comp hx
      simpa using this
    have hball := hω_support hx'
    rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
    have hnorm : ℓ * ‖x‖ < ℓ * (1 / 2 : ℝ) := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ, div_eq_mul_inv] using hball
    have hxnorm : ‖x‖ < 1 / 2 := (mul_lt_mul_iff_of_pos_left hℓ).mp hnorm
    simpa [dist_eq_norm] using hxnorm
  have htrans : (∫ x, omegaProfile (c + x) ∂volume) =
      ∫ x, omegaProfile x ∂volume := by
    exact (measurePreserving_add_left volume c).integral_comp
      (Homeomorph.addLeft c).measurableEmbedding omegaProfile
  have hscale : (∫ x, omegaProfile (c + ℓ • x) ∂volume) =
      (ℓ ^ d)⁻¹ * ∫ x, omegaProfile (c + x) ∂volume := by
    let g : GKEK.Pos d → ℝ := fun z => omegaProfile (c + z)
    calc
      (∫ x, omegaProfile (c + ℓ • x) ∂volume) = ∫ x, g (ℓ • x) ∂volume := by
        rfl
      _ = |(ℓ ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| • ∫ x, g x ∂volume :=
        Measure.integral_comp_smul volume g ℓ
      _ = (ℓ ^ d)⁻¹ * ∫ x, omegaProfile (c + x) ∂volume := by
        simp [g, finrank_euclideanSpace, abs_of_pos (inv_pos.mpr (pow_pos hℓ d)), smul_eq_mul]
  have hprof_unit : ∫ x, bcBogDivergenceUnitProfile c ℓ omegaProfile x ∂volume = 1 := by
    change (∫ x, (ℓ ^ d) * omegaProfile (c + ℓ • x) ∂volume) = 1
    rw [integral_const_mul, hscale, htrans, hω_unit]
    field_simp
  have hformula : omegaProfile = fun x => (1 / ℓ) ^ d *
      bcBogDivergenceUnitProfile c ℓ omegaProfile ((1 / ℓ) • (x - c)) := by
    funext x
    simp only [bcBogDivergenceUnitProfile]
    have harg : c + ℓ • ((1 / ℓ) • (x - c)) = x := by
      rw [smul_smul]
      have hmul : ℓ * (1 / ℓ) = 1 := by field_simp
      rw [hmul, one_smul]
      abel
    rw [harg]
    have hpow : (1 / ℓ) ^ d * ℓ ^ d = 1 := by
      rw [one_div, ← mul_pow, inv_mul_cancel₀ hℓ.ne', one_pow]
    symm
    calc
      (1 / ℓ) ^ d * (ℓ ^ d * omegaProfile x) =
          ((1 / ℓ) ^ d * ℓ ^ d) * omegaProfile x := by ring
      _ = omegaProfile x := by rw [hpow, one_mul]
  exact ⟨hprof_smooth, hprof_compact, hprof_support, hprof_unit, hformula⟩

private theorem bcBogDivergence_segment_ftc {d : ℕ} (φ : GKEK.Pos d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (y z : GKEK.Pos d) (ε : ℝ) (hε : ε ≤ 1) :
    ∫ t in Set.Icc ε 1,
        inner ℝ (z - y) (gradient φ (y + t • (z - y))) ∂volume =
      φ z - φ (y + ε • (z - y)) := by
  let p : ℝ → GKEK.Pos d := fun t => y + t • (z - y)
  let g : ℝ → ℝ := fun t => φ (p t)
  have hp : ContDiff ℝ ∞ p := by
    fun_prop
  have hg : ContDiff ℝ ∞ g := hφ.comp hp
  have hderiv (t : ℝ) : deriv g t = inner ℝ (gradient φ (p t)) (z - y) := by
    have hline : HasDerivAt p (z - y) t := by
      convert (hasDerivAt_id t).smul_const (z - y) |>.const_add y using 1 <;> simp [p]
    have hφd : DifferentiableAt ℝ φ (p t) := hφ.differentiable (by norm_num) (p t)
    have hcomp := hφd.hasFDerivAt.comp_hasDerivAt t hline
    calc
      deriv g t = fderiv ℝ φ (p t) (z - y) := by
        change deriv (φ ∘ p) t = _
        rw [hcomp.deriv]
      _ = inner ℝ (gradient φ (p t)) (z - y) := by rw [inner_gradient_left]
  calc
    (∫ t in Set.Icc ε 1,
        inner ℝ (z - y) (gradient φ (y + t • (z - y))) ∂volume) =
      ∫ t in ε..1, inner ℝ (z - y) (gradient φ (p t)) ∂volume := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hε]
    _ = ∫ t in ε..1, deriv g t ∂volume :=
      intervalIntegral.integral_congr fun t _ => by
        rw [real_inner_comm, hderiv]
    _ = g 1 - g ε := by
      rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hg.contDiffOn.of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) hε]
    _ = φ z - φ (y + ε • (z - y)) := by
      simp [g, p]

private theorem bcBogDivergence_integral_affine {d : ℕ} (y : GKEK.Pos d)
    (t : ℝ) (ht : 0 < t) (g : GKEK.Pos d → ℝ) :
    ∫ x, g x ∂volume = t ^ d * ∫ z, g (y + t • (z - y)) ∂volume := by
  let a : GKEK.Pos d := (1 - t) • y
  let G : GKEK.Pos d → ℝ := fun z => g (a + z)
  have htrans : (∫ x, g (a + x) ∂volume) = ∫ x, g x ∂volume := by
    exact (measurePreserving_add_left volume a).integral_comp
      (Homeomorph.addLeft a).measurableEmbedding g
  have hscale : (∫ x, G (t • x) ∂volume) =
      (t ^ d)⁻¹ * ∫ x, G x ∂volume := by
    have h := Measure.integral_comp_smul volume G t
    simpa [G, finrank_euclideanSpace, smul_eq_mul,
      abs_of_pos (inv_pos.mpr (pow_pos ht d))] using h
  calc
    (∫ x, g x ∂volume) = ∫ x, G x ∂volume := htrans.symm
    _ = t ^ d * ∫ x, G (t • x) ∂volume := by
      rw [hscale]
      field_simp [ne_of_gt (pow_pos ht d)]
    _ = t ^ d * ∫ z, g (y + t • (z-y)) ∂volume := by
      congr 2
      funext z
      dsimp [G, a]
      congr 1
      module

private theorem bcBogDivergence_kernel_integrand_substitution {d : ℕ}
    (omegaProfile φ : GKEK.Pos d → ℝ) (y : GKEK.Pos d) (t : ℝ) (ht : 0 < t) :
    ∫ x, inner ℝ
        ((omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y))) (gradient φ x) ∂volume =
      ∫ z, omegaProfile z *
        inner ℝ (z-y) (gradient φ (y + t • (z-y))) ∂volume := by
  let g : GKEK.Pos d → ℝ := fun x => inner ℝ
    ((omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
      (t⁻¹ • (x-y))) (gradient φ x)
  have hpow : (t ^ d) * t ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast t d, ← Real.rpow_add ht]
    simp
  calc
    _ = t ^ d * ∫ z, g (y + t • (z-y)) ∂volume :=
      bcBogDivergence_integral_affine y t ht g
    _ = ∫ z, t ^ d * g (y + t • (z-y)) ∂volume := by rw [integral_const_mul]
    _ = ∫ z, omegaProfile z *
        inner ℝ (z-y) (gradient φ (y + t • (z-y))) ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      dsimp [g]
      have harg : y + t⁻¹ • ((y + t • (z-y))-y) = z := by
        rw [add_sub_cancel_left, smul_smul]
        rw [inv_mul_cancel₀ ht.ne', one_smul]
        abel
      have hvec : t⁻¹ • ((y + t • (z-y))-y) = z-y := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      rw [harg, hvec, inner_smul_left]
      calc
        t ^ d * (omegaProfile z * t ^ (-(d : ℝ)) *
            inner ℝ (z-y) (gradient φ (y + t • (z-y)))) =
          (t ^ d * t ^ (-(d : ℝ))) * omegaProfile z *
            inner ℝ (z-y) (gradient φ (y + t • (z-y))) := by ring
        _ = omegaProfile z * inner ℝ (z-y)
            (gradient φ (y + t • (z-y))) := by rw [hpow, one_mul]

private theorem bcBogDivergence_cube_norm_bound {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    {x : GKEK.Pos d} (hx : x ∈ Q) :
    ‖x-c‖ ≤ Real.sqrt (d : ℝ) * (ℓ/2) := by
  have hcoord : ∀ i : Fin d, |x i-c i| < ℓ/2 := by
    rw [hQ] at hx
    exact hx
  have hsum : (∑ i : Fin d, ‖(x-c) i‖ ^ 2) ≤ (d : ℝ) * (ℓ/2) ^ 2 := by
    calc
      (∑ i : Fin d, ‖(x-c) i‖ ^ 2) ≤ ∑ i : Fin d, (ℓ/2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Real.norm_eq_abs]
        have habs : |(x-c) i| ≤ ℓ/2 := by
          simpa using (le_of_lt (hcoord i))
        have hfac : (0 : ℝ) ≤ (ℓ/2 - |(x-c) i|) * (ℓ/2 + |(x-c) i|) :=
          mul_nonneg (sub_nonneg.mpr habs) (add_nonneg (by positivity) (abs_nonneg _))
        nlinarith [sq_abs ((x-c) i)]
      _ = (d : ℝ) * (ℓ/2) ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · calc
      (∑ i : Fin d, ‖(x-c) i‖ ^ 2) ≤ (d : ℝ) * (ℓ/2) ^ 2 := hsum
      _ = (Real.sqrt (d : ℝ) * (ℓ/2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]

private theorem bcBogDivergence_bump_support_norm {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {z : GKEK.Pos d} (hz : z ∈ tsupport omegaProfile) :
    ‖z-c‖ ≤ Real.sqrt (d : ℝ) * (ℓ/2) := by
  have hzball : dist z c < ℓ/2 := hω_support hz
  have hz' : ‖z-c‖ < ℓ/2 := by simpa [dist_eq_norm] using hzball
  have hroot : 1 ≤ Real.sqrt (d : ℝ) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (Nat.succ_le_of_lt hd)
  have hhalf : ℓ/2 ≤ Real.sqrt (d : ℝ) * (ℓ/2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot) (by positivity : 0 ≤ ℓ/2)]
  exact le_trans hz'.le hhalf

private theorem bcBogDivergence_segment_norm_bound {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y z x : GKEK.Pos d} {t : ℝ}
    (hy : y ∈ {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    (hz : z ∈ tsupport omegaProfile) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : x = (1-t) • y + t • z) :
    ‖x-c‖ ≤ Real.sqrt (d : ℝ) * (ℓ/2) := by
  have hyb := bcBogDivergence_cube_norm_bound hd c ℓ hℓ
    {x | ∀ i : Fin d, |x i-c i| < ℓ/2} rfl hy
  have hzb := bcBogDivergence_bump_support_norm hd c ℓ hℓ omegaProfile hω_support hz
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hcoeff : 0 ≤ 1-t := by linarith
  rw [hx]
  have hdecomp : (1-t) • y + t • z - c = (1-t) • (y-c) + t • (z-c) := by
    module
  calc
    ‖(1-t) • y + t • z - c‖ =
        ‖(1-t) • (y-c) + t • (z-c)‖ := by rw [hdecomp]
    _ ≤ ‖(1-t) • (y-c)‖ + ‖t • (z-c)‖ := norm_add_le _ _
    _ = (1-t) * ‖y-c‖ + t * ‖z-c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hcoeff, Real.norm_of_nonneg ht0]
    _ ≤ (1-t) * (Real.sqrt (d : ℝ) * (ℓ/2)) +
        t * (Real.sqrt (d : ℝ) * (ℓ/2)) := by
          gcongr
    _ = Real.sqrt (d : ℝ) * (ℓ/2) := by ring

private theorem bcBogDivergence_gradient_norm_bound {d : ℕ}
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ x, ‖gradient φ x‖ ≤ C := by
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hfdc : HasCompactSupport (fderiv ℝ φ) := hφc.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hfd.bounded_above_of_compact_support hfdc
  refine ⟨C, fun x => ?_⟩
  calc
    ‖gradient φ x‖ = ‖fderiv ℝ φ x‖ := by
      rw [← toDual_gradient]
      exact (LinearIsometryEquiv.norm_map
        (InnerProductSpace.toDual ℝ (GKEK.Pos d)) (gradient φ x)).symm
    _ ≤ C := hC x

private theorem bcBogDivergence_L2_pairing_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : ℕ} {u v : α → GKEK.Pos d}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖∫ x, inner ℝ (u x) (v x) ∂μ‖ ≤
      (eLpNorm u 2 μ).toReal * (eLpNorm v 2 μ).toReal := by
  let u₂ : α →₂[μ] GKEK.Pos d := hu.toLp u
  let v₂ : α →₂[μ] GKEK.Pos d := hv.toLp v
  have hrep : inner ℝ u₂ v₂ = ∫ x, inner ℝ (u x) (v x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    simp [u₂, v₂, hux, hvx]
  calc
    _ = ‖inner ℝ u₂ v₂‖ := by rw [hrep]
    _ ≤ ‖u₂‖ * ‖v₂‖ := norm_inner_le_norm _ _
    _ = (eLpNorm u 2 μ).toReal * (eLpNorm v 2 μ).toReal := by
      simp [u₂, v₂, Lp.norm_toLp]

private theorem bcBogDivergence_gradient_memLp {d : ℕ}
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    MemLp (gradient φ) 2 volume := by
  let E : GKEK.Pos d ≃ₗᵢ⋆[ℝ] StrongDual ℝ (GKEK.Pos d) :=
    InnerProductSpace.toDual ℝ (GKEK.Pos d)
  have hgrad_eq : gradient φ = fun x => E.symm (fderiv ℝ φ x) := by
    funext x
    apply E.injective
    simp [E]
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hgrad : Continuous (gradient φ) := by
    rw [hgrad_eq]
    exact E.symm.continuous.comp hfd
  have hfdc : HasCompactSupport (fderiv ℝ φ) := hφc.fderiv (𝕜 := ℝ)
  have hgradc : HasCompactSupport (gradient φ) := by
    rw [hgrad_eq]
    exact hfdc.comp_left (by simp)
  exact hgrad.memLp_of_hasCompactSupport hgradc

private theorem bcBogDivergence_lipschitz_bound {d : ℕ}
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖φ y - φ x‖ ≤ C * ‖y-x‖ := by
  obtain ⟨C, hC⟩ := bcBogDivergence_gradient_norm_bound φ hφ hφc
  have hCnonneg : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hfd : ∀ x, ‖fderiv ℝ φ x‖ ≤ C := by
    intro x
    calc
      ‖fderiv ℝ φ x‖ = ‖gradient φ x‖ := by
        rw [← toDual_gradient]
        exact (LinearIsometryEquiv.norm_map
          (InnerProductSpace.toDual ℝ (GKEK.Pos d)) (gradient φ x))
      _ ≤ C := hC x
  refine ⟨C, hCnonneg, ?_⟩
  intro x y
  exact (convex_univ : Convex ℝ (Set.univ : Set (GKEK.Pos d)))
    |>.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφ.differentiable (by norm_num) z)
      (fun z _ => hfd z) (Set.mem_univ _) (Set.mem_univ _)

set_option linter.style.haveILetI false in
private theorem bcBogDivergence_endpoint_pairing_zero {d : ℕ}
    (Q : Set (GKEK.Pos d)) (f omegaProfile φ : GKEK.Pos d → ℝ)
    (hQmeas : MeasurableSet Q)
    (hQfinite : volume Q < ⊤)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hω_compact : HasCompactSupport omegaProfile)
    (hω_unit : ∫ z, omegaProfile z ∂volume = 1)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hf : MemLp f 2 (volume.restrict Q)) :
    ∫ y in Q, f y * ∫ z, omegaProfile z * (φ y - φ z) ∂volume ∂volume =
      (∫ y in Q, f y * φ y ∂volume) -
        (∫ y in Q, f y ∂volume) * (∫ z, omegaProfile z * φ z ∂volume) := by
  let μQ := volume.restrict Q
  letI bcBogDivergenceEndpointFiniteQ : IsFiniteMeasure μQ := by
    dsimp [μQ]
    exact isFiniteMeasure_restrict.2 hQfinite.ne
  have hfint : Integrable f μQ := hf.integrable (by norm_num)
  have hωint : Integrable omegaProfile volume :=
    hω_smooth.continuous.integrable_of_hasCompactSupport hω_compact
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφmeas : AEStronglyMeasurable φ volume := hφ.continuous.aestronglyMeasurable
  have hωφint : Integrable (fun z => omegaProfile z * φ z) volume :=
    hωint.mul_bdd hφmeas (Eventually.of_forall hCφ)
  let Mφ := ∫ z, omegaProfile z * φ z ∂volume
  have hinner (y : GKEK.Pos d) :
      ∫ z, omegaProfile z * (φ y - φ z) ∂volume = φ y - Mφ := by
    have hterm1 : Integrable (fun z => φ y * omegaProfile z) volume :=
      hωint.const_mul (φ y)
    calc
      _ = ∫ z, (φ y * omegaProfile z - omegaProfile z * φ z) ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        ring
      _ = (∫ z, φ y * omegaProfile z ∂volume) - Mφ := by
        rw [integral_sub hterm1 hωφint]
      _ = φ y - Mφ := by
        rw [integral_const_mul, hω_unit]
        ring
  have hφQmeas : AEStronglyMeasurable φ μQ :=
    hφ.continuous.aestronglyMeasurable.restrict
  have hφQbound : ∀ᵐ y ∂μQ, ‖φ y‖ ≤ Cφ :=
    Eventually.of_forall hCφ
  have hfφint : Integrable (fun y => f y * φ y) μQ := hfint.mul_bdd hφQmeas hφQbound
  have hφminusMeas : AEStronglyMeasurable (fun y => φ y - Mφ) μQ :=
    hφQmeas.sub (aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ : GKEK.Pos d => Mφ) μQ)
  have hφminusBound : ∀ᵐ y ∂μQ, ‖φ y - Mφ‖ ≤ Cφ + ‖Mφ‖ := by
    filter_upwards [hφQbound] with y hy
    calc
      ‖φ y - Mφ‖ ≤ ‖φ y‖ + ‖Mφ‖ := norm_sub_le _ _
      _ ≤ Cφ + ‖Mφ‖ := by nlinarith
  have hfφminusInt : Integrable (fun y => f y * (φ y - Mφ)) μQ :=
    hfint.mul_bdd hφminusMeas hφminusBound
  have hfMInt : Integrable (fun y => f y * Mφ) μQ := hfint.mul_const Mφ
  calc
    _ = ∫ y in Q, f y * (φ y - Mφ) ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hQmeas] with y hy
      rw [hinner]
    _ = ∫ y in Q, (f y * φ y - f y * Mφ) ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      ring
    _ = (∫ y in Q, f y * φ y ∂volume) -
          (∫ y in Q, f y ∂volume) * Mφ := by
      rw [integral_sub hfφint hfMInt, integral_mul_const]
    _ = _ := by rfl

set_option linter.style.haveILetI false in
private theorem bcBogDivergence_endpoint_pairing_error {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ/2))
    (hω_unit : ∫ z, omegaProfile z ∂volume = 1)
    (f : GKEK.Pos d → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    |(∫ y in Q, f y * ∫ z, omegaProfile z *
        (φ (y+ε • (z-y)) - φ z) ∂volume ∂volume) -
      ((∫ y in Q, f y * φ y ∂volume) -
        (∫ y in Q, f y ∂volume) * (∫ z, omegaProfile z * φ z ∂volume))| ≤
      ε * ((2 * (Real.sqrt (d : ℝ) * (ℓ/2)) *
          (Classical.choose (bcBogDivergence_lipschitz_bound φ hφ hφc))) *
        (∫ y in Q, ‖f y‖ ∂volume) * (∫ z, ‖omegaProfile z‖ ∂volume)) := by
  let μQ : Measure (GKEK.Pos d) := volume.restrict Q
  let μProd : Measure (GKEK.Pos d × GKEK.Pos d) := μQ.prod volume
  let R : ℝ := Real.sqrt (d : ℝ) * (ℓ/2)
  have hQmeas : MeasurableSet Q := by rw [hQ]; measurability
  have hQsub : Q ⊆ Metric.closedBall c R := by
    intro y hy
    have h := bcBogDivergence_cube_norm_bound hd c ℓ hℓ Q hQ hy
    simpa [R, Metric.mem_closedBall, dist_eq_norm] using h
  have hQfinite : volume Q < ⊤ :=
    (measure_mono hQsub).trans_lt (isCompact_closedBall c R).measure_lt_top
  letI bcBogDivergenceEndpointFiniteQ : IsFiniteMeasure μQ := by
    dsimp [μQ]
    exact isFiniteMeasure_restrict.2 hQfinite.ne
  have hfint : Integrable f μQ := hf.integrable (by norm_num)
  have hωint : Integrable omegaProfile volume :=
    hω_smooth.continuous.integrable_of_hasCompactSupport hω_compact
  have hωabs : Integrable (fun z => ‖omegaProfile z‖) volume := hωint.norm
  have hωmeas : AEStronglyMeasurable omegaProfile volume :=
    hω_smooth.continuous.aestronglyMeasurable
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  let Lφ : ℝ := Classical.choose (bcBogDivergence_lipschitz_bound φ hφ hφc)
  have hLφspec := Classical.choose_spec (bcBogDivergence_lipschitz_bound φ hφ hφc)
  have hLφnonneg : 0 ≤ Lφ := hLφspec.1
  have hLφ : ∀ x y, ‖φ y-φ x‖ ≤ Lφ*‖y-x‖ := hLφspec.2
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hRnonneg : 0 ≤ R := hRpos.le
  have hEconstnonneg : 0 ≤ Lφ * (2*R) := by positivity
  have hphiBound : ∀ x, ‖φ x‖ ≤ Cφ := hCφ
  let Mφ := ∫ z, omegaProfile z * φ z ∂volume
  have hωφint : Integrable (fun z => omegaProfile z * φ z) volume :=
    hωint.mul_bdd (hφ.continuous.aestronglyMeasurable) (Eventually.of_forall hphiBound)
  have hδbound (y : GKEK.Pos d) (hy : y ∈ Q) (z : GKEK.Pos d)
      (hz : z ∈ tsupport omegaProfile) :
      ‖φ (y+ε • (z-y)) - φ y‖ ≤ ε * (Lφ * (2*R)) := by
    have hyN := bcBogDivergence_cube_norm_bound hd c ℓ hℓ Q hQ hy
    have hzN := bcBogDivergence_bump_support_norm hd c ℓ hℓ omegaProfile hω_support hz
    have hdist : ‖z-y‖ ≤ 2*R := by
      calc
        ‖z-y‖ = ‖(z-c)-(y-c)‖ := by congr 1; abel
        _ ≤ ‖z-c‖ + ‖y-c‖ := norm_sub_le _ _
        _ ≤ R+R := add_le_add hzN hyN
        _ = 2*R := by ring
    have hstep : ‖(y+ε • (z-y))-y‖ = ε * ‖z-y‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    calc
      ‖φ (y+ε • (z-y)) - φ y‖ ≤ Lφ * ‖(y+ε • (z-y))-y‖ := hLφ y (y+ε • (z-y))
      _ = Lφ * (ε * ‖z-y‖) := by rw [hstep]
      _ = (ε*Lφ)*‖z-y‖ := by ring
      _ ≤ (ε*Lφ)*(2*R) := mul_le_mul_of_nonneg_left hdist (mul_nonneg hε hLφnonneg)
      _ = ε * (Lφ * (2*R)) := by ring
  have hbaseInt : Integrable (fun p : GKEK.Pos d × GKEK.Pos d =>
      f p.1 * omegaProfile p.2) μProd := hfint.mul_prod hωint
  have hbaseNormInt : Integrable (fun p : GKEK.Pos d × GKEK.Pos d =>
      ‖f p.1‖ * ‖omegaProfile p.2‖) μProd := hfint.norm.mul_prod hωabs
  let δ : GKEK.Pos d × GKEK.Pos d → ℝ := fun p =>
    φ (p.1+ε • (p.2-p.1)) - φ p.1
  let E : GKEK.Pos d × GKEK.Pos d → ℝ := fun p =>
    f p.1 * omegaProfile p.2 * δ p
  have hδcont : Continuous δ := by
    dsimp [δ]
    fun_prop
  have hδglobalBound : ∀ p, ‖δ p‖ ≤ 2*Cφ := by
    intro p
    calc
      ‖δ p‖ ≤ ‖φ (p.1+ε • (p.2-p.1))‖ + ‖φ p.1‖ := norm_sub_le _ _
      _ ≤ 2*Cφ := by nlinarith [hphiBound (p.1+ε • (p.2-p.1)), hphiBound p.1]
  have hEint : Integrable E μProd := by
    exact hbaseInt.mul_bdd hδcont.aestronglyMeasurable
      (Eventually.of_forall hδglobalBound)
  have hEpartialInt : Integrable (fun y => ∫ z, E (y,z) ∂volume) μQ :=
    hEint.integral_prod_left
  have hinnerZero (y : GKEK.Pos d) :
      ∫ z, omegaProfile z * (φ y-φ z) ∂volume = φ y-Mφ := by
    have hterm1 : Integrable (fun z => φ y * omegaProfile z) volume := hωint.const_mul _
    calc
      _ = ∫ z, (φ y * omegaProfile z-omegaProfile z*φ z) ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        ring_nf
      _ = (∫ z, φ y * omegaProfile z ∂volume)-Mφ := by
        rw [integral_sub hterm1 hωφint]
      _ = φ y-Mφ := by
        rw [integral_const_mul, hω_unit]
        ring
  have hδzint (y : GKEK.Pos d) :
      Integrable (fun z => omegaProfile z *
        (φ (y+ε • (z-y))-φ y)) volume := by
    have hδzcont : Continuous (fun z => φ (y+ε • (z-y))-φ y) := by fun_prop
    have hδzbound : ∀ᵐ z ∂volume,
        ‖φ (y+ε • (z-y))-φ y‖ ≤ 2*Cφ := by
      filter_upwards with z
      calc
        ‖φ (y+ε • (z-y))-φ y‖ ≤ ‖φ (y+ε • (z-y))‖+‖φ y‖ := norm_sub_le _ _
        _ ≤ 2*Cφ := by nlinarith [hphiBound (y+ε • (z-y)), hphiBound y]
    exact hωint.mul_bdd hδzcont.aestronglyMeasurable hδzbound
  have hdecomp (y : GKEK.Pos d) :
      f y * ∫ z, omegaProfile z *
          (φ (y+ε • (z-y))-φ z) ∂volume =
        f y * (φ y-Mφ) + ∫ z, E (y,z) ∂volume := by
    have hsplit := integral_add (hωint.mul_bdd
      ((continuous_const.sub hφ.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        calc
          ‖φ y-φ z‖ ≤ ‖φ y‖+‖φ z‖ := norm_sub_le _ _
          _ ≤ 2*Cφ := by nlinarith [hphiBound y, hphiBound z])) (hδzint y)
    calc
      _ = f y * (∫ z, omegaProfile z*(φ y-φ z) ∂volume +
              ∫ z, omegaProfile z*(φ (y+ε • (z-y))-φ y) ∂volume) := by
        congr 1
        calc
          _ = ∫ z, (omegaProfile z*(φ y-φ z) +
                omegaProfile z*(φ (y+ε • (z-y))-φ y)) ∂volume := by
                  apply integral_congr_ae
                  filter_upwards with z
                  ring
          _ = _ := hsplit
      _ = f y*(φ y-Mφ) + ∫ z, E (y,z) ∂volume := by
        rw [hinnerZero]
        rw [show (∫ z, E (y,z) ∂volume) =
          f y * ∫ z, omegaProfile z*(φ (y+ε • (z-y))-φ y) ∂volume by
            rw [show (fun z => E (y,z)) =
              fun z => f y * (omegaProfile z*(φ (y+ε • (z-y))-φ y)) by
                funext z; simp [E, δ]; ring, integral_const_mul]]
        ring
  have hA0funInt : Integrable (fun y => f y*(φ y-Mφ)) μQ := by
    have hmeas : AEStronglyMeasurable (fun y => φ y-Mφ) μQ :=
      hφ.continuous.sub continuous_const |>.aestronglyMeasurable.restrict
    have hbound : ∀ᵐ y ∂μQ, ‖φ y-Mφ‖ ≤ Cφ+‖Mφ‖ := by
      filter_upwards with y
      calc
        ‖φ y-Mφ‖ ≤ ‖φ y‖+‖Mφ‖ := norm_sub_le _ _
        _ ≤ Cφ+‖Mφ‖ := by nlinarith [hphiBound y]
    exact hfint.mul_bdd hmeas hbound
  have hAEouter :
      (∫ y in Q, f y * ∫ z, omegaProfile z *
        (φ (y+ε • (z-y))-φ z) ∂volume ∂volume) =
      (∫ y in Q, f y*(φ y-Mφ) ∂volume) +
        (∫ p, E p ∂μProd) := by
    calc
      _ = ∫ y, (f y*(φ y-Mφ) + ∫ z, E (y,z) ∂volume) ∂μQ := by
        apply integral_congr_ae
        filter_upwards with y
        exact hdecomp y
      _ = _ := by
        rw [integral_add hA0funInt hEpartialInt, integral_prod E hEint]
  have hA0 := bcBogDivergence_endpoint_pairing_zero Q f omegaProfile φ hQmeas
    hQfinite hω_smooth hω_compact hω_unit hφ hφc hf
  have hA0fun :
      ∫ y in Q, f y*(φ y-Mφ) ∂volume =
        ∫ y in Q, f y * ∫ z, omegaProfile z*(φ y-φ z) ∂volume ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hQmeas] with y hy
    rw [hinnerZero]
  have hyProd : ∀ᵐ p ∂μProd, p.1 ∈ Q := by
    rw [Measure.ae_prod_iff_ae_ae (hQmeas.preimage measurable_fst)]
    filter_upwards [ae_restrict_mem hQmeas] with y hy
    filter_upwards with z
    exact hy
  have hEboundPoint : ∀ᵐ p ∂μProd,
      ‖E p‖ ≤ ε*(Lφ*(2*R))*(‖f p.1‖*‖omegaProfile p.2‖) := by
    filter_upwards [hyProd] with p hp
    rcases p with ⟨y,z⟩
    by_cases hz : z ∈ tsupport omegaProfile
    · have hδ := hδbound y hp z hz
      simp only [E, δ, norm_mul, norm_mul]
      calc
        ‖f y‖ * ‖omegaProfile z‖ * ‖φ (y+ε • (z-y))-φ y‖ ≤
            ‖f y‖ * ‖omegaProfile z‖ * (ε*(Lφ*(2*R))) := by
              gcongr
        _ = ε*(Lφ*(2*R))*(‖f y‖*‖omegaProfile z‖) := by ring
    · have hωz : omegaProfile z = 0 := by
        by_contra hne
        apply hz
        exact subset_tsupport _ (by simpa [Function.mem_support] using hne)
      simp [E, hωz]
  have hmajInt : Integrable (fun p : GKEK.Pos d × GKEK.Pos d =>
      ε*(Lφ*(2*R))*(‖f p.1‖*‖omegaProfile p.2‖)) μProd :=
    hbaseNormInt.const_mul (ε*(Lφ*(2*R)))
  have hErrnorm : ‖∫ p, E p ∂μProd‖ ≤
      ε*(Lφ*(2*R)) *
        ((∫ y in Q, ‖f y‖ ∂volume) * (∫ z, ‖omegaProfile z‖ ∂volume)) := by
    calc
      _ ≤ ∫ p, ‖E p‖ ∂μProd := norm_integral_le_integral_norm E
      _ ≤ ∫ p, ε*(Lφ*(2*R))*(‖f p.1‖*‖omegaProfile p.2‖) ∂μProd :=
        integral_mono_ae hEint.norm hmajInt hEboundPoint
      _ = ε*(Lφ*(2*R)) *
          ((∫ y in Q, ‖f y‖ ∂volume) * (∫ z, ‖omegaProfile z‖ ∂volume)) := by
        rw [integral_const_mul, integral_prod _ hbaseNormInt]
        simp_rw [integral_const_mul]
        rw [integral_mul_const]
  have hRHS :
      (∫ y in Q, f y*φ y ∂volume) -
          (∫ y in Q, f y ∂volume)*(∫ z, omegaProfile z*φ z ∂volume) =
        ∫ y in Q, f y*(φ y-Mφ) ∂volume := by
    calc
      _ = ∫ y in Q, f y*∫ z, omegaProfile z*(φ y-φ z) ∂volume ∂volume := hA0.symm
      _ = _ := hA0fun.symm
  rw [hAEouter, hRHS]
  have hcancel :
      |((∫ y in Q, f y*(φ y-Mφ) ∂volume) + (∫ p, E p ∂μProd)) -
          (∫ y in Q, f y*(φ y-Mφ) ∂volume)| =
        ‖∫ p, E p ∂μProd‖ := by
    rw [Real.norm_eq_abs]
    congr 1
    ring
  rw [hcancel]
  calc
    _ ≤ ε*(Lφ*(2*R))*
        ((∫ y in Q, ‖f y‖ ∂volume)*(∫ z, ‖omegaProfile z‖ ∂volume)) := hErrnorm
    _ = _ := by dsimp [Lφ, R]; ring

set_option linter.style.haveILetI false in
private theorem bcBogDivergence_truncated_integrand_integrable {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (ℓ ε : ℝ) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    (omegaProfile : GKEK.Pos d → ℝ) (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (_hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ/2))
    (f : GKEK.Pos d → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable
      (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        f p.2.1 * inner ℝ
          ((omegaProfile (p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)) *
            p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1)))
          (gradient φ p.1))
      ((volume.restrict (Metric.closedBall c (Real.sqrt (d : ℝ) * (ℓ/2)))).prod
        ((volume.restrict Q).prod (volume.restrict (Set.Icc ε 1)))) := by
  let R : ℝ := Real.sqrt (d : ℝ) * (ℓ/2)
  let μx := volume.restrict (Metric.closedBall c R)
  let μy := volume.restrict Q
  let μt := volume.restrict (Set.Icc ε 1)
  have hQmeas : MeasurableSet Q := by rw [hQ]; measurability
  have hQbound : Q ⊆ Metric.closedBall c R := by
    intro y hy
    have h := bcBogDivergence_cube_norm_bound hd c ℓ hℓ Q hQ hy
    simpa [R, Metric.mem_closedBall, dist_eq_norm] using h
  have hQfinite : volume Q < ⊤ :=
    (measure_mono hQbound).trans_lt (isCompact_closedBall c R).measure_lt_top
  letI bcBogDivergenceFiniteMeasureQ : IsFiniteMeasure μy := by
    dsimp [μy]
    exact isFiniteMeasure_restrict.2 hQfinite.ne
  have hRpos : 0 < R := by
    dsimp [R]
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) (by linarith)
  have hXfinite : volume (Metric.closedBall c R) < ⊤ :=
    (isCompact_closedBall c R).measure_lt_top
  letI bcBogDivergenceFiniteMeasureBall : IsFiniteMeasure μx := by
    dsimp [μx]
    exact isFiniteMeasure_restrict.2 hXfinite.ne
  letI bcBogDivergenceFiniteMeasureTime : IsFiniteMeasure μt := by
    dsimp [μt]
    apply isFiniteMeasure_restrict.2
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hfint : Integrable f μy := hf.integrable (by norm_num)
  obtain ⟨Cω, hCω⟩ :=
    hω_smooth.continuous.bounded_above_of_compact_support hω_compact
  obtain ⟨Cφ, hCφ⟩ := bcBogDivergence_gradient_norm_bound φ hφ hφc
  let C : ℝ := Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R) * Cφ
  have hCωnonneg : 0 ≤ Cω := (norm_nonneg _).trans (hCω 0)
  have hCφnonneg : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hmaj : Integrable
      (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) => C * ‖f p.2.1‖)
      (μx.prod (μy.prod μt)) := by
    have hfc : Integrable (fun y : GKEK.Pos d => ‖f y‖) μy := hfint.norm
    have hft : Integrable (fun p : GKEK.Pos d × ℝ => ‖f p.1‖) (μy.prod μt) :=
      hfc.comp_fst μt
    have hcx : Integrable (fun _ : GKEK.Pos d => C) μx := integrable_const C
    simpa [μx, μy, μt] using hcx.mul_prod hft
  have hFmeas : AEStronglyMeasurable
      (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        f p.2.1 * inner ℝ
          ((omegaProfile (p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)) *
            p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1)))
          (gradient φ p.1))
      (μx.prod (μy.prod μt)) := by
    have hfprod : AEStronglyMeasurable
        (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) => f p.2.1)
        (μx.prod (μy.prod μt)) := by
      have hfy : AEStronglyMeasurable (fun p : GKEK.Pos d × ℝ => f p.1)
          (μy.prod μt) := hfint.aestronglyMeasurable.comp_fst
      exact hfy.comp_snd
    have hωcont : Continuous omegaProfile := hω_smooth.continuous
    have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
    let E : GKEK.Pos d ≃ₗᵢ⋆[ℝ] StrongDual ℝ (GKEK.Pos d) :=
      InnerProductSpace.toDual ℝ (GKEK.Pos d)
    have hgrad_eq : gradient φ = fun x => E.symm (fderiv ℝ φ x) := by
      funext x
      apply E.injective
      simp [E]
    have hgrad : Continuous (gradient φ) := by
      rw [hgrad_eq]
      exact E.symm.continuous.comp hfd
    let q : GKEK.Pos d × (GKEK.Pos d × ℝ) → GKEK.Pos d :=
      fun p => p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)
    have hq : Measurable q := by fun_prop
    have hprof : Measurable (fun p => omegaProfile (q p)) := hωcont.measurable.comp hq
    have hvec : Measurable (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        (omegaProfile (q p) * p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1))) := by
      fun_prop
    have hgradp : Measurable (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) => gradient φ p.1) :=
      hgrad.measurable.comp measurable_fst
    have hgq : Measurable (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        inner ℝ ((omegaProfile (q p) * p.2.2 ^ (-(d : ℝ))) •
          (p.2.2⁻¹ • (p.1-p.2.1))) (gradient φ p.1)) :=
      Measurable.inner (𝕜 := ℝ) (E := GKEK.Pos d) hvec hgradp
    have hg : Measurable (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        inner ℝ
          ((omegaProfile (p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)) *
            p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1)))
          (gradient φ p.1)) := by
      simpa only [q] using hgq
    exact hfprod.mul hg.aestronglyMeasurable
  have hbound : ∀ᵐ p ∂(μx.prod (μy.prod μt)),
      ‖f p.2.1 * inner ℝ
          ((omegaProfile (p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)) *
            p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1)))
          (gradient φ p.1)‖ ≤ C * ‖f p.2.1‖ := by
    have hyt : ∀ᵐ p ∂(μy.prod μt), p.1 ∈ Q ∧ p.2 ∈ Set.Icc ε 1 := by
      rw [Measure.ae_prod_iff_ae_ae (by measurability)]
      filter_upwards [ae_restrict_mem hQmeas] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ⟨hy, ht⟩
    have hcoords : ∀ᵐ p ∂(μx.prod (μy.prod μt)),
        p.1 ∈ Metric.closedBall c R ∧ p.2.1 ∈ Q ∧ p.2.2 ∈ Set.Icc ε 1 := by
      rw [Measure.ae_prod_iff_ae_ae (by measurability)]
      filter_upwards [ae_restrict_mem (isCompact_closedBall c R).isClosed.measurableSet] with x hx
      filter_upwards [hyt] with yt hyt
      exact ⟨hx, hyt.1, hyt.2⟩
    filter_upwards [hcoords] with p hp
    rcases p with ⟨x,⟨y,t⟩⟩
    rcases hp with ⟨hx,hy,ht⟩
    have hyN := bcBogDivergence_cube_norm_bound hd c ℓ hℓ Q hQ hy
    have hxy : ‖x-y‖ ≤ 2*R := by
      have hxN : ‖x-c‖ ≤ R := by simpa [R, Metric.mem_closedBall, dist_eq_norm] using hx
      have hyN' : ‖y-c‖ ≤ R := by simpa [R] using hyN
      calc
        ‖x-y‖ = ‖(x-c)-(y-c)‖ := by congr 1; abel
        _ ≤ ‖x-c‖ + ‖y-c‖ := norm_sub_le _ _
        _ ≤ R+R := add_le_add hxN hyN'
        _ = 2*R := by ring
    have hpow : t ^ (-(d : ℝ)) ≤ ε ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hε ht.1 (neg_nonpos.mpr (by positivity))
    have htpos : 0 < t := lt_of_lt_of_le hε ht.1
    have hinv : t⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ htpos hε).2 ht.1
    have hvnorm : ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y))‖ ≤ Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R) := by
      calc
        _ = ‖omegaProfile (y + t⁻¹ • (x-y))‖ * t ^ (-(d : ℝ)) * t⁻¹ * ‖x-y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos htpos _), abs_of_pos (inv_pos.mpr htpos),
            ← Real.norm_eq_abs]
          ring
        _ ≤ Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R) := by
          gcongr
          · exact hCω _
    calc
      ‖f y * inner ℝ
          ((omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x-y))) (gradient φ x)‖
          = ‖f y‖ * ‖inner ℝ
              ((omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
                (t⁻¹ • (x-y))) (gradient φ x)‖ := norm_mul _ _
      _ ≤ ‖f y‖ * (‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x-y))‖ * ‖gradient φ x‖) := by
              exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ ‖f y‖ * (Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R) * Cφ) := by
            have hprod :
                ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
                      (t⁻¹ • (x-y))‖ * ‖gradient φ x‖ ≤
                  (Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R)) * Cφ := calc
              ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
                    (t⁻¹ • (x-y))‖ * ‖gradient φ x‖
                  ≤ (Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R)) * ‖gradient φ x‖ :=
                    mul_le_mul_of_nonneg_right hvnorm (norm_nonneg _)
              _ ≤ (Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R)) * Cφ :=
                    mul_le_mul_of_nonneg_left (hCφ x) (by positivity)
            exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = C * ‖f y‖ := by dsimp [C]; ring
  exact hmaj.mono' hFmeas hbound

private theorem bcBogDivergence_kernel_time_support {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (ℓ ε : ℝ) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ/2))
    {x y : GKEK.Pos d} (hy : y ∈ Q) {t : ℝ} (ht : t ∈ Set.Icc ε 1)
    (hx : x ∉ Metric.closedBall c (Real.sqrt (d : ℝ) * (ℓ/2))) :
    omegaProfile (y + t⁻¹ • (x-y)) = 0 := by
  have htpos : 0 < t := lt_of_lt_of_le hε ht.1
  let z := y + t⁻¹ • (x-y)
  by_contra hω
  have hzsupport' : z ∈ Function.support omegaProfile := by
    change omegaProfile z ≠ 0
    simpa [z] using hω
  have hzsupport : z ∈ tsupport omegaProfile := subset_tsupport omegaProfile hzsupport'
  have hycube : y ∈ {x | ∀ i : Fin d, |x i-c i| < ℓ/2} := by simpa [hQ] using hy
  have hxsegment : x = (1-t) • y + t • z := by
    calc
      x = y + t • (z-y) := by
        calc
          x = y + (x-y) := by abel
          _ = y + t • (t⁻¹ • (x-y)) := by
            rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
          _ = y + t • (z-y) := by simp [z]
      _ = (1-t) • y + t • z := by module
  have hbound := bcBogDivergence_segment_norm_bound hd c ℓ hℓ omegaProfile
    hω_support hycube hzsupport ⟨le_trans (le_of_lt hε) ht.1, ht.2⟩ hxsegment
  have hball : x ∈ Metric.closedBall c (Real.sqrt (d : ℝ) * (ℓ/2)) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hbound
  exact (hx hball).elim

set_option linter.style.haveILetI false in
private theorem bcBogDivergence_truncated_vector_integrable {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (ℓ ε : ℝ) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    (omegaProfile : GKEK.Pos d → ℝ) (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (f : GKEK.Pos d → ℝ) (hf : MemLp f 2 (volume.restrict Q)) :
    Integrable
      (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        f p.2.1 • ((omegaProfile (p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)) *
          p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1))))
      ((volume.restrict (Metric.closedBall c (Real.sqrt (d : ℝ) * (ℓ/2)))).prod
        ((volume.restrict Q).prod (volume.restrict (Set.Icc ε 1)))) := by
  let R : ℝ := Real.sqrt (d : ℝ) * (ℓ/2)
  let μx := volume.restrict (Metric.closedBall c R)
  let μy := volume.restrict Q
  let μt := volume.restrict (Set.Icc ε 1)
  have hQmeas : MeasurableSet Q := by rw [hQ]; measurability
  have hQbound : Q ⊆ Metric.closedBall c R := by
    intro y hy
    have h := bcBogDivergence_cube_norm_bound hd c ℓ hℓ Q hQ hy
    simpa [R, Metric.mem_closedBall, dist_eq_norm] using h
  have hQfinite : volume Q < ⊤ :=
    (measure_mono hQbound).trans_lt (isCompact_closedBall c R).measure_lt_top
  letI bcBogDivergenceVectorFiniteQ : IsFiniteMeasure μy := by
    dsimp [μy]
    exact isFiniteMeasure_restrict.2 hQfinite.ne
  have hXfinite : volume (Metric.closedBall c R) < ⊤ :=
    (isCompact_closedBall c R).measure_lt_top
  letI bcBogDivergenceVectorFiniteBall : IsFiniteMeasure μx := by
    dsimp [μx]
    exact isFiniteMeasure_restrict.2 hXfinite.ne
  letI bcBogDivergenceVectorFiniteTime : IsFiniteMeasure μt := by
    dsimp [μt]
    apply isFiniteMeasure_restrict.2
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hfint : Integrable f μy := hf.integrable (by norm_num)
  obtain ⟨Cω, hCω⟩ := hω_smooth.continuous.bounded_above_of_compact_support hω_compact
  let C : ℝ := Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R)
  have hCωnonneg : 0 ≤ Cω := (norm_nonneg _).trans (hCω 0)
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  have hmaj : Integrable
      (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) => C * ‖f p.2.1‖)
      (μx.prod (μy.prod μt)) := by
    have hfc : Integrable (fun y : GKEK.Pos d => ‖f y‖) μy := hfint.norm
    have hft : Integrable (fun p : GKEK.Pos d × ℝ => ‖f p.1‖) (μy.prod μt) :=
      hfc.comp_fst μt
    have hcx : Integrable (fun _ : GKEK.Pos d => C) μx := integrable_const C
    simpa [μx, μy, μt] using hcx.mul_prod hft
  have hFmeas : AEStronglyMeasurable
      (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        f p.2.1 • ((omegaProfile (p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)) *
          p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1))))
      (μx.prod (μy.prod μt)) := by
    have hfprod : AEStronglyMeasurable
        (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) => f p.2.1)
        (μx.prod (μy.prod μt)) := by
      have hfy : AEStronglyMeasurable (fun p : GKEK.Pos d × ℝ => f p.1)
          (μy.prod μt) := hfint.aestronglyMeasurable.comp_fst
      exact hfy.comp_snd
    have hωm : Measurable omegaProfile := hω_smooth.continuous.measurable
    have hq : Measurable (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)) := by fun_prop
    have hωq : Measurable (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        omegaProfile (p.2.1 + p.2.2⁻¹ • (p.1-p.2.1))) := hωm.comp hq
    have hvec : Measurable (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        (omegaProfile (p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)) *
          p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1))) := by fun_prop
    exact hfprod.smul hvec.aestronglyMeasurable
  have hbound : ∀ᵐ p ∂(μx.prod (μy.prod μt)),
      ‖f p.2.1 • ((omegaProfile (p.2.1 + p.2.2⁻¹ • (p.1-p.2.1)) *
          p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1)))‖ ≤ C * ‖f p.2.1‖ := by
    have hyt : ∀ᵐ p ∂(μy.prod μt), p.1 ∈ Q ∧ p.2 ∈ Set.Icc ε 1 := by
      rw [Measure.ae_prod_iff_ae_ae (by measurability)]
      filter_upwards [ae_restrict_mem hQmeas] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ⟨hy, ht⟩
    have hcoords : ∀ᵐ p ∂(μx.prod (μy.prod μt)),
        p.1 ∈ Metric.closedBall c R ∧ p.2.1 ∈ Q ∧ p.2.2 ∈ Set.Icc ε 1 := by
      rw [Measure.ae_prod_iff_ae_ae (by measurability)]
      filter_upwards [ae_restrict_mem (isCompact_closedBall c R).isClosed.measurableSet] with x hx
      filter_upwards [hyt] with yt hyt
      exact ⟨hx, hyt.1, hyt.2⟩
    filter_upwards [hcoords] with p hp
    rcases p with ⟨x,⟨y,t⟩⟩
    rcases hp with ⟨hx,hy,ht⟩
    have hyN := bcBogDivergence_cube_norm_bound hd c ℓ hℓ Q hQ hy
    have hxy : ‖x-y‖ ≤ 2*R := by
      have hxN : ‖x-c‖ ≤ R := by simpa [R, Metric.mem_closedBall, dist_eq_norm] using hx
      have hyN' : ‖y-c‖ ≤ R := by simpa [R] using hyN
      calc
        ‖x-y‖ = ‖(x-c)-(y-c)‖ := by congr 1; abel
        _ ≤ ‖x-c‖ + ‖y-c‖ := norm_sub_le _ _
        _ ≤ R+R := add_le_add hxN hyN'
        _ = 2*R := by ring
    have htpos : 0 < t := lt_of_lt_of_le hε ht.1
    have hpow : t ^ (-(d : ℝ)) ≤ ε ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hε ht.1 (neg_nonpos.mpr (by positivity))
    have hinv : t⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ htpos hε).2 ht.1
    have hvnorm : ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y))‖ ≤ Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R) := by
      calc
        _ = ‖omegaProfile (y + t⁻¹ • (x-y))‖ * t ^ (-(d : ℝ)) * t⁻¹ * ‖x-y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos htpos _), abs_of_pos (inv_pos.mpr htpos),
            ← Real.norm_eq_abs]
          ring
        _ ≤ Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R) := by
          gcongr
          exact hCω _
    calc
      ‖f y • ((omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)))‖
          = ‖f y‖ * ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
              (t⁻¹ • (x-y))‖ := norm_smul _ _
      _ ≤ C * ‖f y‖ := by
        calc
          ‖f y‖ * ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
              (t⁻¹ • (x-y))‖ ≤
            ‖f y‖ * (Cω * ε ^ (-(d : ℝ)) * ε⁻¹ * (2*R)) :=
              mul_le_mul_of_nonneg_left hvnorm (norm_nonneg _)
          _ = C * ‖f y‖ := by dsimp [C]; ring
  exact hmaj.mono' hFmeas hbound

private def bcBogDivergenceTruncatedKernel {d : ℕ}
    (omegaProfile : GKEK.Pos d → ℝ) (ε : ℝ)
    (x y : GKEK.Pos d) : GKEK.Pos d :=
  if x = y then 0 else
    ∫ t in Set.Icc ε 1,
      (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x-y)) ∂volume

private def bcBogDivergenceTruncatedField {d : ℕ}
    (Q : Set (GKEK.Pos d)) (omegaProfile : GKEK.Pos d → ℝ)
    (ε : ℝ) (f : GKEK.Pos d → ℝ) : GKEK.Pos d → GKEK.Pos d :=
  fun x => ∫ y in Q, f y • bcBogDivergenceTruncatedKernel omegaProfile ε x y ∂volume

private theorem bcBogDivergence_truncated_field_zero_outside {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (ℓ ε : ℝ) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ/2))
    (f : GKEK.Pos d → ℝ) {x : GKEK.Pos d}
    (hx : x ∉ Metric.closedBall c (Real.sqrt (d : ℝ) * (ℓ/2))) :
    bcBogDivergenceTruncatedField Q omegaProfile ε f x = 0 := by
  unfold bcBogDivergenceTruncatedField
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (by rw [hQ]; measurability)] with y hy
  unfold bcBogDivergenceTruncatedKernel
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [ite_eq_right hxy]
    have htime : ∀ᵐ t ∂volume.restrict (Set.Icc ε 1),
        (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hω := bcBogDivergence_kernel_time_support hd c ℓ ε hℓ hε Q hQ
        omegaProfile hω_support hy ht hx
      simp [hω]
    rw [integral_eq_zero_of_ae htime]
    simp

set_option linter.style.haveILetI false in
private theorem bcBogDivergence_profile_time_ftc {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (ℓ ε : ℝ) (hℓ : 0 < ℓ)
    (hε1 : ε ≤ 1)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ/2))
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {y : GKEK.Pos d} (hy : y ∈ Q) :
    ∫ t in Set.Icc ε 1, ∫ z,
      omegaProfile z * inner ℝ (z-y) (gradient φ (y+t • (z-y))) ∂volume ∂volume =
      ∫ z, omegaProfile z * (φ z - φ (y+ε • (z-y))) ∂volume := by
  let R : ℝ := Real.sqrt (d : ℝ) * (ℓ/2)
  let μt := volume.restrict (Set.Icc ε 1)
  have hQmeas : MeasurableSet Q := by rw [hQ]; measurability
  have hRpos : 0 < R := by
    dsimp [R]
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) (by linarith)
  letI bcBogDivergenceProfileFiniteTime : IsFiniteMeasure μt := by
    dsimp [μt]
    exact isFiniteMeasure_restrict.2 (measure_Icc_lt_top.ne)
  obtain ⟨Cφ, hCφ⟩ := bcBogDivergence_gradient_norm_bound φ hφ hφc
  have hCφnonneg : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hωint : Integrable omegaProfile volume :=
    hω_smooth.continuous.integrable_of_hasCompactSupport hω_compact
  have hωabs : Integrable (fun z => ‖omegaProfile z‖) volume := hωint.norm
  let C : ℝ := 2*R*Cφ
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  have hmajor : Integrable
      (fun p : ℝ × GKEK.Pos d => C * ‖omegaProfile p.2‖) (μt.prod volume) := by
    have hwt : Integrable (fun _ : ℝ => C) μt := integrable_const C
    simpa [C] using hwt.mul_prod hωabs
  have hωm : Measurable omegaProfile := hω_smooth.continuous.measurable
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  let E : GKEK.Pos d ≃ₗᵢ⋆[ℝ] StrongDual ℝ (GKEK.Pos d) :=
    InnerProductSpace.toDual ℝ (GKEK.Pos d)
  have hgrad_eq : gradient φ = fun x => E.symm (fderiv ℝ φ x) := by
    funext x
    apply E.injective
    simp [E]
  have hgrad : Continuous (gradient φ) := by
    rw [hgrad_eq]
    exact E.symm.continuous.comp hfd
  have hseg : Measurable (fun p : ℝ × GKEK.Pos d => y+p.1 • (p.2-y)) := by
    fun_prop
  have hgradseg : Measurable (fun p : ℝ × GKEK.Pos d =>
      gradient φ (y+p.1 • (p.2-y))) := hgrad.measurable.comp hseg
  have hzy : Measurable (fun p : ℝ × GKEK.Pos d => p.2-y) := by fun_prop
  have hinner : Measurable (fun p : ℝ × GKEK.Pos d =>
      inner ℝ (p.2-y) (gradient φ (y+p.1 • (p.2-y)))) :=
    Measurable.inner hzy hgradseg
  have hωprod : Measurable (fun p : ℝ × GKEK.Pos d => omegaProfile p.2) :=
    hωm.comp measurable_snd
  have hGmeas : AEStronglyMeasurable
      (fun p : ℝ × GKEK.Pos d => omegaProfile p.2 *
        inner ℝ (p.2-y) (gradient φ (y+p.1 • (p.2-y)))) (μt.prod volume) :=
    (hωprod.mul hinner).aestronglyMeasurable
  have hbound : ∀ᵐ p ∂(μt.prod volume),
      ‖omegaProfile p.2 * inner ℝ (p.2-y)
        (gradient φ (y+p.1 • (p.2-y)))‖ ≤ C * ‖omegaProfile p.2‖ := by
    filter_upwards with p
    rcases p with ⟨t,z⟩
    have hprofilezero : omegaProfile z = 0 ∨ z ∈ tsupport omegaProfile := by
      by_cases hz : omegaProfile z = 0
      · exact Or.inl hz
      · right
        apply subset_tsupport omegaProfile
        have hzs : z ∈ Function.support omegaProfile := by
          change omegaProfile z ≠ 0
          exact hz
        exact hzs
    rcases hprofilezero with hzero | hzsupport
    · simp [hzero]
    · have hzN := bcBogDivergence_bump_support_norm hd c ℓ hℓ omegaProfile
        hω_support hzsupport
      have hyN := bcBogDivergence_cube_norm_bound hd c ℓ hℓ Q hQ hy
      have hzyN : ‖z-y‖ ≤ 2*R := by
        have hyN' : ‖y-c‖ ≤ R := by simpa [R] using hyN
        have hzN' : ‖z-c‖ ≤ R := by simpa [R] using hzN
        calc
          ‖z-y‖ = ‖(z-c)-(y-c)‖ := by congr 1; abel
          _ ≤ ‖z-c‖+‖y-c‖ := norm_sub_le _ _
          _ ≤ R+R := add_le_add hzN' hyN'
          _ = 2*R := by ring
      have hgradnonneg : 0 ≤ Cφ := hCφnonneg
      calc
        ‖omegaProfile z * inner ℝ (z-y) (gradient φ (y+t • (z-y)))‖
            = ‖omegaProfile z‖ *
                ‖inner ℝ (z-y) (gradient φ (y+t • (z-y)))‖ := norm_mul _ _
        _ ≤ ‖omegaProfile z‖ *
              (‖z-y‖ * ‖gradient φ (y+t • (z-y))‖) :=
                mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ ‖omegaProfile z‖ * (2*R*Cφ) := by
              exact mul_le_mul_of_nonneg_left (calc
                ‖z-y‖ * ‖gradient φ (y+t • (z-y))‖ ≤
                    (2*R) * ‖gradient φ (y+t • (z-y))‖ :=
                      mul_le_mul_of_nonneg_right hzyN (norm_nonneg _)
                _ ≤ (2*R)*Cφ := mul_le_mul_of_nonneg_left (hCφ _) (by positivity))
                (norm_nonneg _)
        _ = C * ‖omegaProfile z‖ := by dsimp [C]; ring
  have hGint : Integrable
      (fun p : ℝ × GKEK.Pos d => omegaProfile p.2 *
        inner ℝ (p.2-y) (gradient φ (y+p.1 • (p.2-y)))) (μt.prod volume) :=
    hmajor.mono' hGmeas hbound
  calc
    (∫ t in Set.Icc ε 1, ∫ z,
      omegaProfile z * inner ℝ (z-y) (gradient φ (y+t • (z-y))) ∂volume ∂volume)
        = ∫ p : ℝ × GKEK.Pos d,
            omegaProfile p.2 * inner ℝ (p.2-y)
              (gradient φ (y+p.1 • (p.2-y))) ∂(μt.prod volume) := by
          exact (integral_prod _ hGint).symm
    _ = ∫ z, ∫ t in Set.Icc ε 1,
          omegaProfile z * inner ℝ (z-y)
            (gradient φ (y+t • (z-y))) ∂volume ∂volume := by
          exact integral_prod_symm _ hGint
    _ = ∫ z, omegaProfile z * (φ z - φ (y+ε • (z-y))) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [integral_const_mul]
          congr 1
          exact bcBogDivergence_segment_ftc φ hφ y z ε hε1

set_option linter.style.haveILetI false in
private theorem bcBogDivergence_truncated_pairing {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (ℓ ε : ℝ) (hℓ : 0 < ℓ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ/2))
    (f : GKEK.Pos d → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    -∫ x, inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x)
      (gradient φ x) ∂volume =
    ∫ y in Q, f y * ∫ z, omegaProfile z *
      (φ (y+ε • (z-y)) - φ z) ∂volume ∂volume := by
  let R : ℝ := Real.sqrt (d : ℝ) * (ℓ/2)
  let B : Set (GKEK.Pos d) := Metric.closedBall c R
  let μx := volume.restrict B
  let μy := volume.restrict Q
  let μt := volume.restrict (Set.Icc ε 1)
  have hQmeas : MeasurableSet Q := by rw [hQ]; measurability
  have hBmeas : MeasurableSet B := (isCompact_closedBall c R).measurableSet
  letI bcBogDivergencePairFiniteQ : IsFiniteMeasure μy := by
    dsimp [μy]
    apply isFiniteMeasure_restrict.2
    have hQsub : Q ⊆ B := by
      intro y hy
      have h := bcBogDivergence_cube_norm_bound hd c ℓ hℓ Q hQ hy
      simpa [B, R, Metric.mem_closedBall, dist_eq_norm] using h
    exact (measure_mono hQsub).trans_lt (isCompact_closedBall c R).measure_lt_top |>.ne
  letI bcBogDivergencePairFiniteBall : IsFiniteMeasure μx := by
    dsimp [μx, B]
    exact isFiniteMeasure_restrict.2 (isCompact_closedBall c R).measure_lt_top.ne
  letI bcBogDivergencePairFiniteTime : IsFiniteMeasure μt := by
    dsimp [μt]
    exact isFiniteMeasure_restrict.2 (measure_Icc_lt_top.ne)
  have hFint : Integrable
      (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        f p.2.1 * inner ℝ
          ((omegaProfile (p.2.1+p.2.2⁻¹ • (p.1-p.2.1)) *
              p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1)))
          (gradient φ p.1)) (μx.prod (μy.prod μt)) := by
    simpa [R, B, μx, μy, μt] using
      bcBogDivergence_truncated_integrand_integrable hd c ℓ ε hℓ hε Q hQ
        omegaProfile hω_smooth hω_compact hω_support f hf φ hφ hφc
  have hVint : Integrable
      (fun p : GKEK.Pos d × (GKEK.Pos d × ℝ) =>
        f p.2.1 • ((omegaProfile (p.2.1+p.2.2⁻¹ • (p.1-p.2.1)) *
            p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1))))
      (μx.prod (μy.prod μt)) := by
    simpa [R, B, μx, μy, μt] using
      bcBogDivergence_truncated_vector_integrable hd c ℓ ε hℓ hε Q hQ
        omegaProfile hω_smooth hω_compact f hf
  let F : GKEK.Pos d × (GKEK.Pos d × ℝ) → ℝ := fun p =>
    f p.2.1 * inner ℝ
      ((omegaProfile (p.2.1+p.2.2⁻¹ • (p.1-p.2.1)) *
          p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1))) (gradient φ p.1)
  let V : GKEK.Pos d × (GKEK.Pos d × ℝ) → GKEK.Pos d := fun p =>
    f p.2.1 • ((omegaProfile (p.2.1+p.2.2⁻¹ • (p.1-p.2.1)) *
        p.2.2 ^ (-(d : ℝ))) • (p.2.2⁻¹ • (p.1-p.2.1)))
  have hpairAE : ∀ᵐ x ∂μx,
      inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x) (gradient φ x) =
        ∫ p : GKEK.Pos d × ℝ, F (x,p) ∂(μy.prod μt) := by
    filter_upwards [hVint.prod_right_ae] with x hxsec
    have hu : bcBogDivergenceTruncatedField Q omegaProfile ε f x =
        ∫ p : GKEK.Pos d × ℝ, V (x,p) ∂(μy.prod μt) := by
      unfold bcBogDivergenceTruncatedField
      calc
        (∫ y in Q, f y • bcBogDivergenceTruncatedKernel omegaProfile ε x y ∂volume) =
            ∫ y in Q, f y •
              (∫ t in Set.Icc ε 1,
                (omegaProfile (y+t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
                  (t⁻¹ • (x-y)) ∂volume) ∂volume := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_mem hQmeas] with y hy
              by_cases hxy : x = y
              · subst x
                simp [bcBogDivergenceTruncatedKernel]
              · simp [bcBogDivergenceTruncatedKernel, hxy]
        _ = ∫ y in Q, ∫ t in Set.Icc ε 1,
              f y • ((omegaProfile (y+t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
                (t⁻¹ • (x-y))) ∂volume ∂volume := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_mem hQmeas] with y hy
              rw [← integral_smul]
        _ = ∫ p : GKEK.Pos d × ℝ, V (x,p) ∂(μy.prod μt) := by
              symm
              simpa [V] using integral_prod (fun p : GKEK.Pos d × ℝ =>
                f p.1 • ((omegaProfile (p.1+p.2⁻¹ • (x-p.1)) *
                  p.2 ^ (-(d : ℝ))) • (p.2⁻¹ • (x-p.1)))) hxsec
    let L : GKEK.Pos d →L[ℝ] ℝ := innerSL ℝ (gradient φ x)
    have hL (v : GKEK.Pos d) : L v = inner ℝ v (gradient φ x) := by
      change inner ℝ (gradient φ x) v = inner ℝ v (gradient φ x)
      exact real_inner_comm _ _
    calc
      inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x) (gradient φ x) =
          L (bcBogDivergenceTruncatedField Q omegaProfile ε f x) := (hL _).symm
      _ = L (∫ p : GKEK.Pos d × ℝ, V (x,p) ∂(μy.prod μt)) := by rw [hu]
      _ = ∫ p : GKEK.Pos d × ℝ, L (V (x,p)) ∂(μy.prod μt) :=
            (L.integral_comp_comm hxsec).symm
      _ = ∫ p : GKEK.Pos d × ℝ, F (x,p) ∂(μy.prod μt) := by
            apply integral_congr_ae
            filter_upwards with p
            simp [F, V, L]
  have hfieldzero : ∀ {x : GKEK.Pos d}, x ∉ B →
      bcBogDivergenceTruncatedField Q omegaProfile ε f x = 0 := by
    intro x hx
    exact bcBogDivergence_truncated_field_zero_outside hd c ℓ ε hℓ hε Q hQ
      omegaProfile hω_support f (by simpa [B, R] using hx)
  have hglobal :
      ∫ x, inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x)
        (gradient φ x) ∂volume =
        ∫ x in B, inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x)
          (gradient φ x) ∂volume := by
    rw [← integral_indicator hBmeas]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, hfieldzero hx]
  have hpairBall :
      ∫ x in B, inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x)
        (gradient φ x) ∂volume =
        ∫ p : GKEK.Pos d × (GKEK.Pos d × ℝ), F p ∂(μx.prod (μy.prod μt)) := by
    calc
      (∫ x in B, inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x)
          (gradient φ x) ∂volume) =
          ∫ x, inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x)
            (gradient φ x) ∂μx := rfl
      _ = ∫ x, ∫ p : GKEK.Pos d × ℝ, F (x,p) ∂(μy.prod μt) ∂μx :=
            integral_congr_ae hpairAE
      _ = ∫ p : GKEK.Pos d × (GKEK.Pos d × ℝ), F p ∂(μx.prod (μy.prod μt)) :=
            (integral_prod F hFint).symm
  have hFswap :
      ∫ p : GKEK.Pos d × (GKEK.Pos d × ℝ), F p ∂(μx.prod (μy.prod μt)) =
        ∫ p : GKEK.Pos d × ℝ, ∫ x, F (x,p) ∂μx ∂(μy.prod μt) := by
    exact integral_prod_symm F hFint
  have hinnerAE : ∀ᵐ p ∂(μy.prod μt),
      (∫ x, F (x,p) ∂μx) =
        f p.1 * ∫ z, omegaProfile z *
          inner ℝ (z-p.1) (gradient φ (p.1+p.2 • (z-p.1))) ∂volume := by
    have hyt : ∀ᵐ p ∂(μy.prod μt), p.1 ∈ Q ∧ p.2 ∈ Set.Icc ε 1 := by
      rw [Measure.ae_prod_iff_ae_ae (by measurability)]
      filter_upwards [ae_restrict_mem hQmeas] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ⟨hy, ht⟩
    filter_upwards [hyt] with p hp
    rcases p with ⟨y,t⟩
    rcases hp with ⟨hy,ht⟩
    have hzero : ∀ x ∉ B,
        f y * inner ℝ
          ((omegaProfile (y+t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x-y))) (gradient φ x) = 0 := by
      intro x hx
      have hω := bcBogDivergence_kernel_time_support hd c ℓ ε hℓ hε Q hQ
        omegaProfile hω_support hy ht (by simpa [B, R] using hx)
      simp [hω]
    have hRestrict :
        (∫ x in B, f y * inner ℝ
          ((omegaProfile (y+t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x-y))) (gradient φ x) ∂volume) =
        ∫ x, f y * inner ℝ
          ((omegaProfile (y+t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x-y))) (gradient φ x) ∂volume := by
      rw [← integral_indicator hBmeas]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ B
      · simp [hx]
      · simpa [hx] using (hzero x hx).symm
    change (∫ x in B, f y * inner ℝ
          ((omegaProfile (y+t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x-y))) (gradient φ x) ∂volume) = _
    rw [hRestrict, integral_const_mul]
    congr 1
    exact bcBogDivergence_kernel_integrand_substitution omegaProfile φ y t
      (lt_of_lt_of_le hε ht.1)
  have hinnerInt : Integrable (fun p : GKEK.Pos d × ℝ => ∫ x, F (x,p) ∂μx)
      (μy.prod μt) := by
    exact hFint.integral_prod_right
  have hinnerRepl : Integrable
      (fun p : GKEK.Pos d × ℝ => f p.1 * ∫ z, omegaProfile z *
        inner ℝ (z-p.1) (gradient φ (p.1+p.2 • (z-p.1))) ∂volume)
      (μy.prod μt) := hinnerInt.congr hinnerAE
  have hafterSwap :
      ∫ p : GKEK.Pos d × ℝ, ∫ x, F (x,p) ∂μx ∂(μy.prod μt) =
        ∫ y in Q, f y * ∫ t in Set.Icc ε 1, ∫ z,
          omegaProfile z * inner ℝ (z-y) (gradient φ (y+t • (z-y))) ∂volume ∂volume ∂volume := by
    calc
      _ = ∫ p : GKEK.Pos d × ℝ, f p.1 * ∫ z, omegaProfile z *
            inner ℝ (z-p.1) (gradient φ (p.1+p.2 • (z-p.1))) ∂volume
              ∂(μy.prod μt) := integral_congr_ae hinnerAE
      _ = ∫ y in Q, ∫ t in Set.Icc ε 1, f y * ∫ z, omegaProfile z *
            inner ℝ (z-y) (gradient φ (y+t • (z-y))) ∂volume ∂volume ∂volume :=
            integral_prod _ hinnerRepl
      _ = ∫ y in Q, f y * ∫ t in Set.Icc ε 1, ∫ z,
            omegaProfile z * inner ℝ (z-y) (gradient φ (y+t • (z-y))) ∂volume ∂volume ∂volume := by
            congr 1
            funext y
            rw [integral_const_mul]
  calc
    -∫ x, inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x)
        (gradient φ x) ∂volume = -∫ x in B, inner ℝ
          (bcBogDivergenceTruncatedField Q omegaProfile ε f x) (gradient φ x) ∂volume := by
            rw [hglobal]
    _ = -∫ p : GKEK.Pos d × (GKEK.Pos d × ℝ), F p
          ∂(μx.prod (μy.prod μt)) := by rw [hpairBall]
    _ = -∫ p : GKEK.Pos d × ℝ, ∫ x, F (x,p) ∂μx ∂(μy.prod μt) := by
          rw [hFswap]
    _ = -∫ y in Q, f y * ∫ t in Set.Icc ε 1, ∫ z,
          omegaProfile z * inner ℝ (z-y) (gradient φ (y+t • (z-y))) ∂volume ∂volume ∂volume := by
          rw [hafterSwap]
    _ = ∫ y in Q, f y * ∫ z, omegaProfile z *
          (φ (y+ε • (z-y)) - φ z) ∂volume ∂volume := by
          rw [← integral_neg]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hQmeas] with y hy
          have hflip :
              (∫ z, omegaProfile z *
                (φ (y+ε • (z-y)) - φ z) ∂volume) =
                -∫ z, omegaProfile z *
                  (φ z - φ (y+ε • (z-y))) ∂volume := by
            calc
              _ = ∫ z, -(omegaProfile z *
                    (φ z - φ (y+ε • (z-y)))) ∂volume := by
                      apply integral_congr_ae
                      filter_upwards with z
                      ring
              _ = _ := integral_neg _
          rw [bcBogDivergence_profile_time_ftc hd c ℓ ε hℓ hε1 Q hQ
            omegaProfile hω_smooth hω_compact hω_support φ hφ hφc hy]
          rw [hflip]
          ring

/-- (the divergence step in the proof of the Bogovskii right inverse on a cube.) The Bogovskii field
has the distributional divergence identity on a cube. -/
theorem bc_bog_divergence {d : ℕ} (hd : 0 < d) (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i-c i| < ℓ/2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ/2))
    (hω_unit : ∫ x, omegaProfile x ∂volume = 1)
    (f : GKEK.Pos d → ℝ) (hf : MemLp f 2 (volume.restrict Q)) :
    ∀ φ : GKEK.Pos d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      -∫ x, inner ℝ
        (bogovskiiField Q omegaProfile hω_smooth hω_compact f x)
        (gradient φ x) ∂volume =
        (∫ x in Q, f x * φ x ∂volume) -
          (∫ x in Q, f x ∂volume) * (∫ x, omegaProfile x * φ x ∂volume) := by
  intro φ hφ hφc
  let u : GKEK.Pos d → GKEK.Pos d :=
    bogovskiiField Q omegaProfile hω_smooth hω_compact f
  let omegaStar : GKEK.Pos d → ℝ := bcBogDivergenceUnitProfile c ℓ omegaProfile
  have hstar := bcBogDivergenceUnitProfile_properties c ℓ hℓ omegaProfile
    hω_smooth hω_compact hω_support hω_unit
  rcases hstar with ⟨hωstar_smooth, hωstar_compact, hωstar_support,
    hωstar_unit, hωprofile_eq⟩
  have hgradMem : MemLp (gradient φ) 2 volume :=
    bcBogDivergence_gradient_memLp φ hφ hφc
  let Lφ : ℝ := Classical.choose (bcBogDivergence_lipschitz_bound φ hφ hφc)
  have hLφspec := Classical.choose_spec (bcBogDivergence_lipschitz_bound φ hφ hφc)
  have hLφnonneg : 0 ≤ Lφ := hLφspec.1
  have hLφ : ∀ x y, ‖φ y - φ x‖ ≤ Lφ * ‖y - x‖ := hLφspec.2
  let R : ℝ := Real.sqrt (d : ℝ) * (ℓ/2)
  let Cker : ℝ := (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
    (d : ℝ) ^ ((d : ℝ)/2 + 1/2) *
      sSup (Set.range (fun x => ‖omegaStar x‖)) * ℓ
  let CkerPos : ℝ := max Cker 0
  let ef : ℝ := (eLpNorm f 2 (volume.restrict Q)).toReal
  let eg : ℝ := (eLpNorm (gradient φ) 2 volume).toReal
  let If : ℝ := ∫ y in Q, ‖f y‖ ∂volume
  let Iω : ℝ := ∫ z, ‖omegaProfile z‖ ∂volume
  let Kleft : ℝ := CkerPos * ef * eg
  let Kright : ℝ := (2*R*Lφ) * If * Iω
  have hCkerPos : 0 ≤ CkerPos := le_max_right _ _
  have hef : 0 ≤ ef := by dsimp [ef]; positivity
  have heg : 0 ≤ eg := by dsimp [eg]; positivity
  have hIf : 0 ≤ If := by
    dsimp [If]
    exact integral_nonneg (fun _ => by positivity)
  have hIω : 0 ≤ Iω := by
    dsimp [Iω]
    exact integral_nonneg (fun _ => by positivity)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hKleft : 0 ≤ Kleft := by dsimp [Kleft]; positivity
  have hKright : 0 ≤ Kright := by
    dsimp [Kright]
    positivity
  have hKsum : 0 ≤ Kleft + Kright := add_nonneg hKleft hKright
  let lhs : ℝ := -∫ x, inner ℝ (u x) (gradient φ x) ∂volume
  let rhs : ℝ := (∫ x in Q, f x * φ x ∂volume) -
    (∫ x in Q, f x ∂volume) * (∫ x, omegaProfile x * φ x ∂volume)
  change lhs = rhs
  by_contra hne
  have hδpos : 0 < |lhs-rhs| := by
    apply abs_pos.mpr
    exact sub_ne_zero.mpr hne
  let ε : ℝ := min (1/2) (|lhs-rhs|/(2*(Kleft+Kright+1)))
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  have hεle1 : ε ≤ 1 := by
    dsimp [ε]
    exact (min_le_left _ _).trans (by norm_num)
  have hεlt1 : ε < 1 := by
    calc
      ε ≤ 1/2 := by dsimp [ε]; exact min_le_left _ _
      _ < 1 := by norm_num
  have hεsmall : ε*(Kleft+Kright) < |lhs-rhs| := by
    have hdenpos : 0 < 2*(Kleft+Kright+1) := by positivity
    have hεmin : ε ≤ |lhs-rhs|/(2*(Kleft+Kright+1)) := by
      dsimp [ε]
      exact min_le_right _ _
    have hproduct : ε*(2*(Kleft+Kright+1)) ≤ |lhs-rhs| := by
      calc
        _ ≤ (|lhs-rhs|/(2*(Kleft+Kright+1)))*(2*(Kleft+Kright+1)) :=
          mul_le_mul_of_nonneg_right hεmin hdenpos.le
        _ = _ := by field_simp
    nlinarith [hproduct, hδpos, hεpos, hKsum]
  have hKernel := bc_bog_kernel_bounds hd c ℓ hℓ Q hQ omegaStar omegaProfile
    hωstar_smooth hωstar_compact hωstar_support hωstar_unit hωprofile_eq
    hω_smooth hω_compact hω_support f hf ε hεpos hεlt1
  dsimp only at hKernel
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨huMem, hKernel⟩
  rcases hKernel with ⟨huεMem, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨_, hKernel⟩
  rcases hKernel with ⟨hdiffRaw, _⟩
  let uε : GKEK.Pos d → GKEK.Pos d := fun x =>
    ∫ y in Q, if x = y then 0 else f y •
      (∫ t in Set.Icc ε 1,
        (omegaProfile (y+t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume) ∂volume
  have huεMem' : MemLp uε 2 volume := by
    simpa [uε] using huεMem
  have huεEq : uε =ᵐ[volume] bcBogDivergenceTruncatedField Q omegaProfile ε f := by
    filter_upwards with x
    dsimp [uε, bcBogDivergenceTruncatedField, bcBogDivergenceTruncatedKernel]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]
  have hdiffMem : MemLp (fun x => u x-uε x) 2 volume := huMem.sub huεMem'
  have hdiffRaw' : eLpNorm (fun x => u x-uε x) 2 volume ≤
      ENNReal.ofReal (ε*Cker) * eLpNorm f 2 (volume.restrict Q) := by
    simpa [u, uε, bcBogDivergenceTruncatedField,
      bcBogDivergenceTruncatedKernel, Cker] using hdiffRaw
  have hcoef : ENNReal.ofReal (ε*Cker) ≤ ENNReal.ofReal (ε*CkerPos) :=
    ENNReal.ofReal_le_ofReal (by
      have hC : Cker ≤ CkerPos := le_max_left _ _
      nlinarith [hεpos.le])
  have hdiffBound : eLpNorm (fun x => u x-uε x) 2 volume ≤
      ENNReal.ofReal (ε*CkerPos) * eLpNorm f 2 (volume.restrict Q) := by
    calc
      _ ≤ ENNReal.ofReal (ε*Cker) * eLpNorm f 2 (volume.restrict Q) := hdiffRaw'
      _ ≤ ENNReal.ofReal (ε*CkerPos) * eLpNorm f 2 (volume.restrict Q) := by
        gcongr
  have hdiffToReal : (eLpNorm (fun x => u x-uε x) 2 volume).toReal ≤ ε*CkerPos*ef := by
    have hboundfinite : ENNReal.ofReal (ε*CkerPos) *
        eLpNorm f 2 (volume.restrict Q) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
    have h := ENNReal.toReal_mono hboundfinite hdiffBound
    dsimp [ef]
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hεpos.le hCkerPos),
      hf.eLpNorm_ne_top] using h
  let Iu : ℝ := ∫ x, inner ℝ (u x) (gradient φ x) ∂volume
  let Iuε : ℝ := ∫ x, inner ℝ (uε x) (gradient φ x) ∂volume
  have hIuInt : Integrable (fun x => inner ℝ (u x) (gradient φ x)) volume :=
    (L2.integrable_inner (huMem.toLp u) (hgradMem.toLp (gradient φ))).congr (by
      filter_upwards [huMem.coeFn_toLp, hgradMem.coeFn_toLp] with x hux hgradx
      exact congrArg₂ (inner ℝ) hux hgradx)
  have hIuεInt : Integrable (fun x => inner ℝ (uε x) (gradient φ x)) volume :=
    (L2.integrable_inner (huεMem'.toLp uε) (hgradMem.toLp (gradient φ))).congr (by
      filter_upwards [huεMem'.coeFn_toLp, hgradMem.coeFn_toLp] with x hux hgradx
      exact congrArg₂ (inner ℝ) hux hgradx)
  have hPairSub : Iu-Iuε =
      ∫ x, inner ℝ (u x-uε x) (gradient φ x) ∂volume := by
    dsimp [Iu, Iuε]
    rw [← integral_sub hIuInt hIuεInt]
    apply integral_congr_ae
    filter_upwards with x
    simp
  have hPairBound : |Iu-Iuε| ≤ ε*Kleft := by
    calc
      |Iu-Iuε| = ‖∫ x, inner ℝ (u x-uε x) (gradient φ x) ∂volume‖ := by
        rw [hPairSub, Real.norm_eq_abs]
      _ ≤ (eLpNorm (fun x => u x-uε x) 2 volume).toReal * eg :=
        bcBogDivergence_L2_pairing_bound hdiffMem hgradMem
      _ ≤ ε*CkerPos*ef*eg := by
        exact mul_le_mul_of_nonneg_right hdiffToReal (by dsimp [eg]; positivity)
      _ = ε*Kleft := by dsimp [Kleft]; ring
  have htrunc := bcBogDivergence_truncated_pairing hd c ℓ ε hℓ hεpos hεle1
    Q hQ omegaProfile hω_smooth hω_compact hω_support f hf φ hφ hφc
  have hIuεEq :
      ∫ x, inner ℝ (uε x) (gradient φ x) ∂volume =
        ∫ x, inner ℝ (bcBogDivergenceTruncatedField Q omegaProfile ε f x)
          (gradient φ x) ∂volume := by
    apply integral_congr_ae
    filter_upwards [huεEq] with x hx
    rw [hx]
  have hRight := bcBogDivergence_endpoint_pairing_error hd c ℓ hℓ Q hQ
    omegaProfile hω_smooth hω_compact hω_support hω_unit f hf φ hφ hφc ε hεpos.le
  have hRightBound : |(-Iuε)-rhs| ≤ ε*Kright := by
    have htrunc' : -Iuε =
        ∫ y in Q, f y * ∫ z, omegaProfile z *
          (φ (y+ε • (z-y))-φ z) ∂volume ∂volume := by
      dsimp [Iuε]
      rw [hIuεEq]
      exact htrunc
    rw [htrunc']
    calc
      _ ≤ ε*((2*R*Lφ) * If * Iω) := by
        simpa only [Lφ, If, Iω, R] using hRight
      _ = ε*Kright := rfl
  have hTotal : |lhs-rhs| ≤ ε*(Kleft+Kright) := by
    calc
      |lhs-rhs| ≤ |lhs-(-Iuε)| + |(-Iuε)-rhs| := abs_sub_le _ _ _
      _ ≤ ε*Kleft + ε*Kright := add_le_add ?_ hRightBound
      _ = ε*(Kleft+Kright) := by ring
    · calc
        |lhs - (-Iuε)| = |Iu-Iuε| := by
          rw [show lhs - (-Iuε) = -(Iu-Iuε) by
            dsimp [lhs, Iu]
            ring]
          rw [abs_neg]
        _ ≤ ε*Kleft := hPairBound
  exact (not_lt_of_ge hTotal hεsmall)

end GKEK.Internal.Wells
