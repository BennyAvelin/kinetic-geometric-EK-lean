/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The cutoff remainder in the kinetic force energy estimate
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the finite-measure cutoff
remainder estimate used. -/
theorem forceEnergyCutoffRemainder
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 < ε)
    (χ ρ a : α → ℝ) (B P : α → E)
    (hχ : AEStronglyMeasurable χ μ) (hρ : AEStronglyMeasurable ρ μ)
    (hB : AEStronglyMeasurable B μ) (hP : AEStronglyMeasurable P μ)
    (ha : MemLp a ∞ μ) (M X Y Z : ℝ)
    (hM : 0 ≤ M) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hbounds : ∀ᵐ x ∂μ,
      ‖χ x‖ ≤ X ∧ ‖ρ x‖ ≤ M ∧ ‖B x‖ ≤ Y ∧ ‖P x‖ ≤ Z) :
    let R : α → E := fun x =>
      (a x * ρ x) • B x - (ε⁻¹ * χ x * a x * ρ x) • P x
    MemLp R 2 μ ∧
      (eLpNorm R 2 μ).toReal ≤
        M * (Y + ε⁻¹ * X * Z) * Real.sqrt ((μ Set.univ).toReal) * (eLpNorm a ∞ μ).toReal := by
  dsimp only
  let R : α → E := fun x =>
    (a x * ρ x) • B x - (ε⁻¹ * χ x * a x * ρ x) • P x
  let C : ℝ := M * (Y + ε⁻¹ * X * Z)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have haesm : AEStronglyMeasurable a μ := ha.aestronglyMeasurable
  have hcoeff₁ : AEStronglyMeasurable (fun x => a x * ρ x) μ := haesm.mul hρ
  have hcoeff₂₁ : AEStronglyMeasurable (fun x => ε⁻¹ * χ x) μ :=
    aestronglyMeasurable_const.mul hχ
  have hcoeff₂₂ : AEStronglyMeasurable (fun x => ε⁻¹ * χ x * a x) μ :=
    hcoeff₂₁.mul haesm
  have hcoeff₂ : AEStronglyMeasurable (fun x => ε⁻¹ * χ x * a x * ρ x) μ :=
    hcoeff₂₂.mul hρ
  have hR : AEStronglyMeasurable R μ := by
    change AEStronglyMeasurable
      ((fun x => a x * ρ x) • B - (fun x => ε⁻¹ * χ x * a x * ρ x) • P) μ
    exact (hcoeff₁.smul hB).sub (hcoeff₂.smul hP)
  have hsmall : ∀ᵐ x ∂μ, ‖R x‖ ≤ C * |a x| := by
    filter_upwards [hbounds] with x hx
    rcases hx with ⟨hχx, hρx, hBx, hPx⟩
    have hχabs : |χ x| ≤ X := by simpa using hχx
    have hρabs : |ρ x| ≤ M := by simpa using hρx
    have hepsInv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
    have hfirst : |a x * ρ x| * ‖B x‖ ≤ |a x| * M * Y := by
      rw [abs_mul]
      calc
        |a x| * |ρ x| * ‖B x‖ ≤ |a x| * M * ‖B x‖ := by gcongr
        _ ≤ |a x| * M * Y := by gcongr
    have hsecond :
        |ε⁻¹ * χ x * a x * ρ x| * ‖P x‖ ≤ ε⁻¹ * X * |a x| * M * Z := by
      simp only [abs_mul, abs_of_nonneg hepsInv]
      calc
        ε⁻¹ * |χ x| * |a x| * |ρ x| * ‖P x‖ ≤
            ε⁻¹ * X * |a x| * M * ‖P x‖ := by gcongr
        _ ≤ ε⁻¹ * X * |a x| * M * Z := by gcongr
    dsimp [R]
    calc
      ‖(a x * ρ x) • B x - (ε⁻¹ * χ x * a x * ρ x) • P x‖ ≤
          ‖(a x * ρ x) • B x‖ + ‖(ε⁻¹ * χ x * a x * ρ x) • P x‖ := norm_sub_le _ _
      _ = |a x * ρ x| * ‖B x‖ + |ε⁻¹ * χ x * a x * ρ x| * ‖P x‖ := by
        simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |a x| * M * Y + ε⁻¹ * X * |a x| * M * Z := add_le_add hfirst hsecond
      _ = C * |a x| := by dsimp [C]; ring
  have ha2 : MemLp a 2 μ := ha.mono_exponent (by norm_num)
  have habs : MemLp (fun x => |a x|) 2 μ := by
    simpa [Real.norm_eq_abs] using ha2.norm
  have hmajor : MemLp (fun x => C * |a x|) 2 μ := habs.const_mul C
  have hRmem : MemLp R 2 μ := hmajor.mono' hR hsmall
  have hRnorm : eLpNorm R 2 μ ≤ ENNReal.ofReal C * eLpNorm a 2 μ := by
    calc
      eLpNorm R 2 μ ≤ eLpNorm (fun x => C * |a x|) 2 μ := by
        apply eLpNorm_mono_ae hR
        filter_upwards [hsmall] with x hx
        simpa [Real.norm_eq_abs, abs_of_nonneg hC, abs_abs] using hx
      _ = ENNReal.ofReal C * eLpNorm a 2 μ := by
        calc
          eLpNorm (fun x => C * |a x|) 2 μ =
              eLpNorm (C • fun x => ‖a x‖) 2 μ := by
                congr 1
          _ = ‖C‖ₑ * eLpNorm (fun x => ‖a x‖) 2 μ := eLpNorm_const_smul _ _ _ _
          _ = ENNReal.ofReal C * eLpNorm a 2 μ := by
                rw [eLpNorm_norm a haesm]
                have hnormC : ‖C‖ₑ = ENNReal.ofReal C := by
                  exact Real.eNorm_eq_ofReal hC
                rw [hnormC]
  have hEmbed : eLpNorm a 2 μ ≤ eLpNorm a ∞ μ * (μ Set.univ) ^ (1 / 2 : ℝ) := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (2 : ℝ≥0∞)) (q := ∞) (by norm_num) haesm)
  have hRglobal :
      eLpNorm R 2 μ ≤ ENNReal.ofReal C * eLpNorm a ∞ μ * (μ Set.univ) ^ (1 / 2 : ℝ) := by
    calc
      eLpNorm R 2 μ ≤ ENNReal.ofReal C * eLpNorm a 2 μ := hRnorm
      _ ≤ ENNReal.ofReal C * (eLpNorm a ∞ μ * (μ Set.univ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hEmbed (by positivity)
      _ = ENNReal.ofReal C * eLpNorm a ∞ μ * (μ Set.univ) ^ (1 / 2 : ℝ) := by ring
  have hRHSfinite :
      ENNReal.ofReal C * eLpNorm a ∞ μ * (μ Set.univ) ^ (1 / 2 : ℝ) < ∞ := by
    finiteness
  have hreal := ENNReal.toReal_mono hRHSfinite.ne hRglobal
  refine ⟨?_, ?_⟩
  · simpa [R] using hRmem
  · calc
      (eLpNorm R 2 μ).toReal ≤
          (ENNReal.ofReal C * eLpNorm a ∞ μ * (μ Set.univ) ^ (1 / 2 : ℝ)).toReal := hreal
      _ = M * (Y + ε⁻¹ * X * Z) * Real.sqrt ((μ Set.univ).toReal) *
          (eLpNorm a ∞ μ).toReal := by
        simp only [ENNReal.toReal_mul]
        rw [ENNReal.toReal_ofReal hC, Real.sqrt_eq_rpow]
        rw [← ENNReal.toReal_rpow (μ Set.univ) (1 / 2 : ℝ)]
        dsimp [C]
        ring

end GKEK.Internal.Cauchy
