/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Finite momentum energy on the closed time strip
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Assembly

/-- A step in the proof of the specialization of the Cauchy lemma to Borel sets and global time
(Lions, : an open-strip spacetime `L²` momentum gradient has finite squared energy on the
corresponding closed strip. -/
theorem momentum_energy_icc_of_memLp_ioo {d : ℕ} (μ : Measure (GKEK.Phase d)) [SFinite μ]
    (T : ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G 2 ((volume.restrict (Set.Ioo 0 T)).prod μ)) :
    ∫⁻ t in Set.Icc 0 T, ∫⁻ x, ‖G (t, x)‖ₑ ^ 2 ∂μ < (⊤ : ℝ≥0∞) := by
  have hOpenFinite :
      ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂((volume.restrict (Set.Ioo 0 T)).prod μ) <
        (⊤ : ℝ≥0∞) :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hG.eLpNorm_lt_top
  have hOpenFiniteNat :
      ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂((volume.restrict (Set.Ioo 0 T)).prod μ) <
        (⊤ : ℝ≥0∞) := by
    calc
      ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂((volume.restrict (Set.Ioo 0 T)).prod μ) =
          ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂((volume.restrict (Set.Ioo 0 T)).prod μ) := by
        apply lintegral_congr
        intro z
        simp
      _ < (⊤ : ℝ≥0∞) := hOpenFinite
  have hTonelli :
      ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂((volume.restrict (Set.Ioo 0 T)).prod μ) =
        ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖G (t, x)‖ₑ ^ (2 : ℕ) ∂μ ∂volume :=
    MeasureTheory.lintegral_prod
      (μ := volume.restrict (Set.Ioo 0 T)) (ν := μ)
      (fun z : ℝ × GKEK.Phase d => ‖G z‖ₑ ^ (2 : ℕ))
      ((hG.aestronglyMeasurable.eNorm).pow_const 2)
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc, ← hTonelli]
  exact hOpenFiniteNat

end GKEK.Internal.Assembly

end
