/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Three-term localized forcing norm -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

/-- A step in the proof of the localized forcing bounds. The `L²` norm of a sum of three scalar
majorants is bounded by the sum of their individual norms. -/
theorem localized_forcing_lpNorm_two_majorant
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {G : α → E} {f S : α → ℝ} {cG cf : ℝ}
    (hG : MemLp G 2 μ) (hf : MemLp f 2 μ) (hS : MemLp S 2 μ)
    (hcG : 0 ≤ cG) (hcf : 0 ≤ cf) :
    (eLpNorm (fun z => cG * ‖G z‖ + cf * |f z| + |S z|) 2 μ).toReal ≤
      cG * (eLpNorm G 2 μ).toReal + cf * (eLpNorm f 2 μ).toReal +
        (eLpNorm S 2 μ).toReal := by
  let u : α → ℝ := fun z => cG * ‖G z‖
  let v : α → ℝ := fun z => cf * |f z|
  let w : α → ℝ := fun z => |S z|
  have hGnorm : MemLp (fun z => ‖G z‖) 2 μ := hG.norm
  have hfnorm : MemLp (fun z => |f z|) 2 μ := by
    simpa [Real.norm_eq_abs] using hf.norm
  have hSnorm : MemLp (fun z => |S z|) 2 μ := by
    simpa [Real.norm_eq_abs] using hS.norm
  have hu : MemLp u 2 μ := by
    change MemLp (cG • (fun z => ‖G z‖)) 2 μ
    exact hGnorm.const_smul cG
  have hv : MemLp v 2 μ := by
    change MemLp (cf • (fun z => |f z|)) 2 μ
    exact hfnorm.const_smul cf
  have hw : MemLp w 2 μ := hSnorm
  have huv : MemLp (u + v) 2 μ := hu.add hv
  have hscaleG : lpNorm u 2 μ = cG * (eLpNorm G 2 μ).toReal := by
    change lpNorm (cG • (fun z => ‖G z‖)) 2 μ = _
    rw [lpNorm_const_smul, lpNorm_norm hG.aestronglyMeasurable,
      ← toReal_eLpNorm]
    simp [abs_of_nonneg hcG]
  have hscaleF : lpNorm v 2 μ = cf * (eLpNorm f 2 μ).toReal := by
    change lpNorm (cf • (fun z => |f z|)) 2 μ = _
    rw [lpNorm_const_smul, lpNorm_fun_abs hf.aestronglyMeasurable,
      ← toReal_eLpNorm]
    simp [abs_of_nonneg hcf]
  have hscaleS : lpNorm w 2 μ = (eLpNorm S 2 μ).toReal := by
    change lpNorm (fun z => |S z|) 2 μ = _
    rw [lpNorm_fun_abs hS.aestronglyMeasurable, ← toReal_eLpNorm]
  have htriangle : lpNorm (u + v) 2 μ ≤ lpNorm u 2 μ + lpNorm v 2 μ :=
    lpNorm_add_le hu (by norm_num)
  calc
    (eLpNorm (fun z => cG * ‖G z‖ + cf * |f z| + |S z|) 2 μ).toReal =
        lpNorm (u + v + w) 2 μ := by
          rw [toReal_eLpNorm]
          rfl
    _ ≤ lpNorm (u + v) 2 μ + lpNorm w 2 μ :=
      lpNorm_add_le huv (by norm_num)
    _ ≤ lpNorm u 2 μ + lpNorm v 2 μ + lpNorm w 2 μ :=
      add_le_add htriangle le_rfl
    _ = cG * (eLpNorm G 2 μ).toReal + cf * (eLpNorm f 2 μ).toReal +
        (eLpNorm S 2 μ).toReal := by rw [hscaleG, hscaleF, hscaleS]

end GKEK.Internal.Regularity

end
