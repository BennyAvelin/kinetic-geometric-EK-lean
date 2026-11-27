/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity.IntegralMulL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Weighted Poincaré–Wirtinger estimate

The bump-weighted mean differs from the ordinary mean by a bounded (L^2) pairing.
-/

@[expose] public noncomputable section

open MeasureTheory Set ENNReal
open scoped ENNReal

namespace GKEK.Internal.Wells

local instance instWellsWeightedPoincareFactTwoLe : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

local instance instWellsWeightedPoincareHolderTriple :
    HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

/-- A step in the proof of equation (eq:local-moment-velocity). -/
theorem exists_weighted_poincare_wirtinger_l2 {d : ℕ}
    (Ω : TopologicalSpace.Opens (GKEK.Pos d))
    (hconv : Convex ℝ (Ω : Set (GKEK.Pos d)))
    (hb : Bornology.IsBounded (Ω : Set (GKEK.Pos d)))
    (ζ : GKEK.Pos d → ℝ)
    (hζ : MemLp ζ 2 (volume.restrict (Ω : Set (GKEK.Pos d))))
    (hζ_integral : ∫ p in (Ω : Set (GKEK.Pos d)), ζ p ∂volume = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : TauCeti.W1p volume Ω 2,
      eLpNorm (fun p => TauCeti.W1p.value w p -
        ∫ y in (Ω : Set (GKEK.Pos d)), TauCeti.W1p.value w y * ζ y ∂volume) 2
          (volume.restrict (Ω : Set (GKEK.Pos d))) ≤
        ENNReal.ofReal C * eLpNorm
          (TauCeti.W1p.gradient w : GKEK.Pos d → GKEK.Pos d) 2
            (volume.restrict (Ω : Set (GKEK.Pos d))) := by
  let μ : Measure (GKEK.Pos d) := volume.restrict (Ω : Set (GKEK.Pos d))
  have hfinite : volume (Ω : Set (GKEK.Pos d)) ≠ ∞ := by
    exact ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne
  have hΩne : volume (Ω : Set (GKEK.Pos d)) ≠ 0 := by
    intro hzero
    have hμzero : μ = 0 := by
      simp [μ, Measure.restrict_eq_zero.mpr hzero]
    have hζint : ∫ p, ζ p ∂μ = 1 := by
      change (∫ p in (Ω : Set (GKEK.Pos d)), ζ p ∂volume) = 1
      exact hζ_integral
    simp [hμzero] at hζint
  have instWellsWeightedPoincareFiniteMeasure : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simpa [μ, Measure.restrict_apply_univ] using hfinite.lt_top
  let oneNorm : ℝ≥0∞ := eLpNorm (fun _ : GKEK.Pos d => (1 : ℝ)) 2 μ
  let zetaNorm : ℝ≥0∞ := eLpNorm ζ 2 μ
  let k : ℝ := volume.real (Metric.ball (0 : GKEK.Pos d) 1) *
    Metric.diam (Ω : Set (GKEK.Pos d)) ^ (Module.finrank ℝ (GKEK.Pos d) + 1) /
      volume.real (Ω : Set (GKEK.Pos d))
  let D : ℝ := 1 + oneNorm.toReal * zetaNorm.toReal
  let C : ℝ := k * D
  have hΩrealpos : 0 < volume.real (Ω : Set (GKEK.Pos d)) :=
    ENNReal.toReal_pos hΩne hfinite
  have hone : MemLp (fun _ : GKEK.Pos d => (1 : ℝ)) 2 μ := memLp_const 1
  have honeTop : oneNorm ≠ ∞ := by
    exact (show eLpNorm (fun _ : GKEK.Pos d => (1 : ℝ)) 2 μ ≠ ∞ from
      hone.eLpNorm_ne_top)
  have hzetaTop : zetaNorm ≠ ∞ := hζ.eLpNorm_ne_top
  have honeCast : ENNReal.ofReal oneNorm.toReal = oneNorm :=
    ENNReal.ofReal_toReal honeTop
  have hzetaCast : ENNReal.ofReal zetaNorm.toReal = zetaNorm :=
    ENNReal.ofReal_toReal hzetaTop
  have honeReal : 0 ≤ oneNorm.toReal := ENNReal.toReal_nonneg
  have hzetaReal : 0 ≤ zetaNorm.toReal := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := by
    dsimp [k]
    positivity
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (by norm_num) (mul_nonneg honeReal hzetaReal)
  have hDcast : ENNReal.ofReal D = 1 + oneNorm * zetaNorm := by
    dsimp [D]
    rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg honeReal hzetaReal),
      ENNReal.ofReal_mul honeReal,
      honeCast, hzetaCast]
    norm_num
  have hC : 0 ≤ C := mul_nonneg hk hD
  refine ⟨C, hC, ?_⟩
  intro w
  let b : ℝ := ⨍ y in (Ω : Set (GKEK.Pos d)), TauCeti.W1p.value w y ∂volume
  let f : GKEK.Pos d → ℝ := fun p => TauCeti.W1p.value w p - b
  let m : ℝ := ∫ p in (Ω : Set (GKEK.Pos d)), TauCeti.W1p.value w p * ζ p ∂volume
  have hbase : eLpNorm f 2 μ ≤ ENNReal.ofReal k *
      eLpNorm (TauCeti.W1p.gradient w : GKEK.Pos d → GKEK.Pos d) 2 μ := by
    have h := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex
      (p := (2 : ℝ≥0∞)) (mu := volume) (Omega := Ω) (S := (Ω : Set (GKEK.Pos d)))
      (by norm_num) hconv hb Ω.isOpen.measurableSet.nullMeasurableSet subset_rfl hΩne w
    simpa [f, b, k, μ, Lp.eNorm_def] using h
  have hval : MemLp (TauCeti.W1p.value w : GKEK.Pos d → ℝ) 2 μ := by
    exact Lp.memLp (TauCeti.W1p.value w)
  have hf : MemLp f 2 μ := by
    change MemLp ((fun p => TauCeti.W1p.value w p) - fun _ => b) 2 μ
    exact hval.sub (memLp_const b)
  have hζint : ∫ p, ζ p ∂μ = 1 := by
    change (∫ p in (Ω : Set (GKEK.Pos d)), ζ p ∂volume) = 1
    exact hζ_integral
  have hprod : Integrable
      (fun p => TauCeti.W1p.value w p * ζ p) μ :=
    memLp_one_iff_integrable.mp (hval.mul hζ)
  have hsubprod : Integrable (fun p => f p * ζ p) μ :=
    memLp_one_iff_integrable.mp (hf.mul hζ)
  have hzetaInt : Integrable ζ μ := hζ.integrable (by norm_num)
  have hconstprod : Integrable (fun p => b * ζ p) μ := by
    simpa [mul_comm] using hzetaInt.const_mul b
  have hshift : ∫ p, f p * ζ p ∂μ = m - b := by
    calc
      ∫ p, f p * ζ p ∂μ =
          ∫ p, (TauCeti.W1p.value w p * ζ p - b * ζ p) ∂μ := by
            congr 1
            funext p
            simp only [f]
            ring
      _ = (∫ p, TauCeti.W1p.value w p * ζ p ∂μ) -
          ∫ p, b * ζ p ∂μ := integral_sub hprod hconstprod
      _ = (∫ p, TauCeti.W1p.value w p * ζ p ∂μ) -
          b * (∫ p, ζ p ∂μ) := by rw [integral_const_mul]
      _ = m - b := by
        have hm : m = ∫ p, TauCeti.W1p.value w p * ζ p ∂μ := rfl
        rw [hζint, hm]
        simp only [mul_one]
  have hpair : ‖∫ p, f p * ζ p ∂μ‖ₑ ≤ eLpNorm f 2 μ * zetaNorm := by
    exact eNorm_integral_mul_le_eLpNorm_two hf hζ
  have hconst : eLpNorm (fun _ : GKEK.Pos d => b - m) 2 μ ≤
      oneNorm * (eLpNorm f 2 μ * zetaNorm) := by
    calc
      eLpNorm (fun _ : GKEK.Pos d => b - m) 2 μ =
          oneNorm * ‖b - m‖ₑ := by
            have hconstfun : (fun _ : GKEK.Pos d => b - m) =
                (b - m) • (fun _ : GKEK.Pos d => (1 : ℝ)) := by
              funext x
              simp
            rw [hconstfun, eLpNorm_const_smul]
            dsimp [oneNorm]
            ac_rfl
      _ = oneNorm * ‖∫ p, f p * ζ p ∂μ‖ₑ := by
            have hneg : b - m = -(m - b) := by ring
            rw [hneg, eNorm_neg, hshift]
      _ ≤ oneNorm * (eLpNorm f 2 μ * zetaNorm) := by gcongr
  have hdecomp : (fun p => TauCeti.W1p.value w p - m) =
      fun p => f p + (b - m) := by
    funext p
    simp only [f]
    ring
  calc
    eLpNorm (fun p => TauCeti.W1p.value w p - m) 2 μ ≤
        eLpNorm f 2 μ + eLpNorm (fun _ : GKEK.Pos d => b - m) 2 μ := by
      rw [hdecomp]
      exact eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm f 2 μ + oneNorm * (eLpNorm f 2 μ * zetaNorm) :=
      add_le_add le_rfl hconst
    _ = (1 + oneNorm * zetaNorm) * eLpNorm f 2 μ := by
      calc
        _ = (oneNorm * zetaNorm) * eLpNorm f 2 μ + 1 * eLpNorm f 2 μ := by ac_rfl
        _ = (1 + oneNorm * zetaNorm) * eLpNorm f 2 μ := by
          rw [add_mul, one_mul]
          ac_rfl
    _ ≤ (ENNReal.ofReal k * eLpNorm
        (TauCeti.W1p.gradient w : GKEK.Pos d → GKEK.Pos d) 2 μ) *
          (1 + oneNorm * zetaNorm) := by
      calc
        _ = (1 + oneNorm * zetaNorm) * eLpNorm f 2 μ := rfl
        _ ≤ (1 + oneNorm * zetaNorm) * (ENNReal.ofReal k * eLpNorm
            (TauCeti.W1p.gradient w : GKEK.Pos d → GKEK.Pos d) 2 μ) := by gcongr
        _ = (ENNReal.ofReal k * eLpNorm
            (TauCeti.W1p.gradient w : GKEK.Pos d → GKEK.Pos d) 2 μ) *
              (1 + oneNorm * zetaNorm) := by ac_rfl
    _ = ENNReal.ofReal C * eLpNorm
        (TauCeti.W1p.gradient w : GKEK.Pos d → GKEK.Pos d) 2 μ := by
      rw [← hDcast]
      rw [show ENNReal.ofReal k *
          eLpNorm (TauCeti.W1p.gradient w : GKEK.Pos d → GKEK.Pos d) 2 μ *
            ENNReal.ofReal D = ENNReal.ofReal k * ENNReal.ofReal D *
              eLpNorm (TauCeti.W1p.gradient w : GKEK.Pos d → GKEK.Pos d) 2 μ by ac_rfl]
      rw [← ENNReal.ofReal_mul hk]

end GKEK.Internal.Wells
