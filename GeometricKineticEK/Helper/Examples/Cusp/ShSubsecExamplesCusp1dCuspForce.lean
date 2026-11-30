/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.cusp1dU
public import GeometricKineticEK.Helper.Cusp.Defs
import GeometricKineticEK.Helper.Assembly.EncCuspForceIntegral

/-!
# Original force data for the one-dimensional cusp example
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Examples.Cusp

private theorem cusp1d_unstable_side {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    {geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU}
    (hunstable : geo.unstable = (fun s : ℝ => 2 * |s|))
    {σ t : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (ht : 0 < t) :
    geo.unstable (σ * t) = 2 * t := by
  have hσ' : σ = -1 ∨ σ = 1 := by simpa using hσ
  have habs : |σ * t| = t := by
    have ht0 : 0 ≤ t := le_of_lt ht
    rcases hσ' with h | h
    · simp [h, abs_of_nonneg ht0]
    · simp [h, abs_of_nonneg ht0]
  rw [hunstable]
  change 2 * |σ * t| = 2 * t
  exact congrArg (fun x : ℝ => 2 * x) habs

private theorem cusp1d_profile_antitone {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    {geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU}
    (hunstable : geo.unstable = (fun s : ℝ => 2 * |s|))
    (σ : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    AntitoneOn (fun t => geo.unstable (σ * t) / t ^ 2) (Ioo (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  change geo.unstable (σ * y) / y ^ 2 ≤ geo.unstable (σ * x) / x ^ 2
  rw [cusp1d_unstable_side hunstable hσ hx.1,
    cusp1d_unstable_side hunstable hσ hy.1]
  have hform (t : ℝ) (ht : 0 < t) : 2 * t / t ^ 2 = 2 / t := by
    field_simp [ne_of_gt ht]
  rw [hform x hx.1, hform y hy.1]
  exact (div_le_div_iff₀ hy.1 hx.1).2 (by nlinarith)

private theorem cusp1d_profile_integral_finite
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    {geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU}
    (hunstable : geo.unstable = (fun s : ℝ => 2 * |s|))
    (σ : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    (∫⁻ t in Ioc (0 : ℝ) (1 / 2),
      (ENNReal.ofReal (Real.sqrt (geo.unstable (σ * t))))⁻¹ ∂volume) < ∞ := by
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) / 2 > -1)
  have hpowIoc : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ))
      (Ioc (0 : ℝ) (1 / 2)) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).2 hpow
  have hconst : IntegrableOn
      (fun t : ℝ => (Real.sqrt (2 : ℝ))⁻¹ * t ^ (-1 / 2 : ℝ))
      (Ioc (0 : ℝ) (1 / 2)) volume := hpowIoc.const_mul _
  have hreal : IntegrableOn (fun t : ℝ => (Real.sqrt (2 * t))⁻¹)
      (Ioc (0 : ℝ) (1 / 2)) volume := by
    refine hconst.congr_fun ?_ measurableSet_Ioc
    intro t ht
    change (Real.sqrt (2 : ℝ))⁻¹ * t ^ (-1 / 2 : ℝ) =
      (Real.sqrt (2 * t))⁻¹
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) t, mul_inv]
    have hroot : (Real.sqrt t)⁻¹ = t ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt ht.1)]
      norm_num
    rw [hroot]
  have hrealFinite :
      (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal ((Real.sqrt (2 * t))⁻¹) ∂volume) < ∞ :=
    hreal.lintegral_lt_top
  have hrec := GKEK.Internal.Assembly.cuspForceIntegral geo.unstable (1 / 2) σ
    (by norm_num) hσ geo.unstable_convex
    (by
      intro t ht
      exact geo.unstable_nonneg (σ * t))
  calc
    (∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        (ENNReal.ofReal (Real.sqrt (geo.unstable (σ * t))))⁻¹ ∂volume) =
      ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal ((Real.sqrt (geo.unstable (σ * t)))⁻¹) ∂volume := by
          apply setLIntegral_congr_fun measurableSet_Ioc
          intro t ht
          change (ENNReal.ofReal (Real.sqrt (geo.unstable (σ * t))))⁻¹ =
            ENNReal.ofReal ((Real.sqrt (geo.unstable (σ * t)))⁻¹)
          have hpos : 0 < geo.unstable (σ * t) := by
            rw [cusp1d_unstable_side hunstable hσ ht.1]
            nlinarith [ht.1]
          simpa [ne_of_gt hpos] using (hrec.1 t ht).symm
    _ = ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal ((Real.sqrt (2 * t))⁻¹) ∂volume := by
          apply setLIntegral_congr_fun measurableSet_Ioc
          intro t ht
          change ENNReal.ofReal ((Real.sqrt (geo.unstable (σ * t)))⁻¹) =
            ENNReal.ofReal ((Real.sqrt (2 * t))⁻¹)
          rw [cusp1d_unstable_side hunstable hσ ht.1]
    _ < ∞ := hrealFinite

private theorem cusp1d_mixedRemainder_eq_sq
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    {geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU}
    (hrem : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ geo.transverseDomain,
      GKEK.Internal.Cusp.cuspRemainder geo.chart GKEK.cusp1dU geo.height
        geo.unstable geo.transverse s y = s ^ 2)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {y : EuclideanSpace ℝ (Fin 0)}
    (hy : y ∈ geo.transverseDomain) :
    GKEK.Internal.Cusp.cuspMixedRemainder geo.chart GKEK.cusp1dU geo.height
      geo.unstable geo.transverse s y = s ^ 2 := by
  change GKEK.Internal.Cusp.cuspRemainder geo.chart GKEK.cusp1dU geo.height
      geo.unstable geo.transverse s y -
    GKEK.Internal.Cusp.cuspRemainder geo.chart GKEK.cusp1dU geo.height
      geo.unstable geo.transverse 0 y = s ^ 2
  rw [hrem s hs y hy]
  have hzero := hrem 0 (by norm_num) y hy
  rw [hzero]
  ring

private theorem cusp1d_mixedRemainder_deriv_abs
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    {geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU}
    (hrem : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ geo.transverseDomain,
      GKEK.Internal.Cusp.cuspRemainder geo.chart GKEK.cusp1dU geo.height
        geo.unstable geo.transverse s y = s ^ 2)
    {s : ℝ} (hs : s ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2))
    {y : EuclideanSpace ℝ (Fin 0)} (hy : y ∈ geo.transverseDomain) :
    |deriv (fun t : ℝ => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart
      GKEK.cusp1dU geo.height geo.unstable geo.transverse t y) s| = 2 * |s| := by
  have hs1 : s ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> linarith [hs.1, hs.2]
  have heq : (fun t : ℝ => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart
      GKEK.cusp1dU geo.height geo.unstable geo.transverse t y) =ᶠ[𝓝 s]
      fun t => t ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hs1] with t ht
    exact cusp1d_mixedRemainder_eq_sq hrem ht hy
  have hpoly : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hderiv := hpoly.congr_of_eventuallyEq heq
  rw [hderiv.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Section (sh:subsec:examples); manuscript and force assumption. -/
theorem cusp1dForce {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    (geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU)
    (hgeo : geo.height = 1 ∧ geo.radius = 1 ∧
      geo.transverseDomain = ({0} : Set (EuclideanSpace ℝ (Fin 0))) ∧
      geo.unstable = (fun s : ℝ => 2 * |s|) ∧
      geo.transverse = (fun _ : EuclideanSpace ℝ (Fin 0) => 0) ∧
      geo.modulus = (fun t : ℝ => t ^ 2 / 4) ∧ geo.compactRadius = 1 ∧
      geo.saddleRadius = 1 / 2 ∧
      (∀ s : ℝ, geo.chart.symm (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 0)))) =
        EuclideanSpace.single 0 s) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ geo.transverseDomain,
        GKEK.Internal.Cusp.cuspRemainder geo.chart GKEK.cusp1dU geo.height
          geo.unstable geo.transverse s y = s ^ 2)) :
    ∃ force : GKEK.Internal.Cusp.CuspOriginalForceData geo,
      force.a₁ = 1 / 2 ∧ force.C = 2 ∧
      (∀ᵐ z ∂(volume.restrict (Ioo (-force.a₁) force.a₁ ×ˢ geo.transverseDomain)),
        |deriv (fun s => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart
          GKEK.cusp1dU geo.height geo.unstable geo.transverse s z.2) z.1| = 2 * |z.1|) := by
  rcases hgeo with ⟨_, hradius, _, hunstable, htransverse, _, _, _, _, hrem⟩
  have hderivAE :
      ∀ᵐ z ∂(volume.restrict (Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ geo.transverseDomain)),
        |deriv (fun s => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart
          GKEK.cusp1dU geo.height geo.unstable geo.transverse s z.2) z.1| = 2 * |z.1| := by
    filter_upwards [ae_restrict_mem
      (isOpen_Ioo.measurableSet.prod geo.transverseDomain_open.measurableSet)] with z hz
    exact cusp1d_mixedRemainder_deriv_abs hrem hz.1 hz.2
  let force : GKEK.Internal.Cusp.CuspOriginalForceData geo :=
    { a₁ := 1 / 2
      C := 2
      a₁_pos := by norm_num
      a₁_lt := by rw [hradius]; norm_num
      profile_monotone := by
        intro σ hσ
        exact cusp1d_profile_antitone hunstable σ hσ
      profile_integrable := by
        intro σ hσ
        exact cusp1d_profile_integral_finite hunstable σ hσ
      C_nonneg := by norm_num
      linear_force := by
        filter_upwards [hderivAE] with z hz
        change |deriv (fun s => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart
            GKEK.cusp1dU geo.height geo.unstable geo.transverse s z.2) z.1| ≤
            2 * (|z.1| + Real.sqrt (geo.transverse z.2)) ∧
          ‖gradient (fun y => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart
            GKEK.cusp1dU geo.height geo.unstable geo.transverse z.1 y) z.2‖ ≤ 2 * |z.1|
        constructor
        · rw [hz, htransverse]
          simp
        · have hgrad : gradient (fun y => GKEK.Internal.Cusp.cuspMixedRemainder
              geo.chart GKEK.cusp1dU geo.height geo.unstable geo.transverse z.1 y) z.2 =
              (0 : EuclideanSpace ℝ (Fin 0)) := by
            ext i
            exact Fin.elim0 i
          rw [hgrad]
          simp }
  refine ⟨force, rfl, rfl, ?_⟩
  simpa only [force] using hderivAE

end GKEK.Internal.Examples.Cusp
