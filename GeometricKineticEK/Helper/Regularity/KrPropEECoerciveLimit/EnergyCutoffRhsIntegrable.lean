/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropEECoerciveLimit.EnergyCutoffMemLpTop

/-! # Integrability of the energy cutoff right-hand side -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- The coercive limit step in the proof of the kinetic energy estimate: the cutoff derivatives and
cutoff itself are bounded multipliers, so the quadratic and source terms on the right-hand side of
the energy estimate are integrable. -/
theorem energy_cutoff_rhs_integrable {d : ℕ} {μ : Measure (ℝ × GKEK.Phase d)}
    {χ f S : ℝ × GKEK.Phase d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hf : MemLp f 2 μ) (hS : MemLp S 2 μ) :
    Integrable
        (fun z => f z ^ 2 *
          (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
            ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2)) μ ∧
      Integrable (fun z => χ z ^ 2 * f z * |S z|) μ := by
  obtain ⟨hχtop, hgradtop, htransporttop⟩ :=
    energy_cutoff_memLp_top hχ hχc
  have hgradNorm : MemLp (fun z => ‖GKEK.gradP χ z‖) ⊤ μ := hgradtop.norm
  have hgradSq : MemLp (fun z => ‖GKEK.gradP χ z‖ ^ 2) ⊤ μ := by
    convert hgradNorm.mul hgradNorm using 1
    · ext z
      simp only [Pi.mul_apply]
      rw [pow_two]
    · exact ENNReal.HolderTriple.instInfty ⊤
  have hχSq : MemLp (fun z => χ z ^ 2) ⊤ μ := by
    convert hχtop.mul hχtop using 1
    · ext z
      simp only [Pi.mul_apply]
      rw [pow_two]
    · exact ENNReal.HolderTriple.instInfty ⊤
  have hweight :
      MemLp
        (fun z => |GKEK.kineticTransport (fun w => χ w ^ 2) z| +
          ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ⊤ μ := by
    convert (htransporttop.norm.add hgradSq).add hχSq using 1
  have hfSq : Integrable (fun z => f z ^ 2) μ := by
    convert hf.integrable_mul hf using 1
    ext z
    simp only [Pi.mul_apply]
    rw [pow_two]
  have hquadratic :
      Integrable
        (fun z => f z ^ 2 *
          (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
            ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2)) μ :=
    hfSq.mul_of_top_left hweight
  have hSabs : MemLp (fun z => |S z|) 2 μ := by
    simpa only [Real.norm_eq_abs] using hS.norm
  have hfS : Integrable (fun z => f z * |S z|) μ := hf.integrable_mul hSabs
  have hsource : Integrable (fun z => χ z ^ 2 * f z * |S z|) μ := by
    convert hfS.mul_of_top_right hχSq using 1
    ext z
    simp only [Pi.mul_apply]
    rw [pow_two, mul_assoc]
  exact ⟨hquadratic, hsource⟩

end GKEK.Internal.Regularity
