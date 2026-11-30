/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundRemainderBounds

/-!
# Local Lipschitz regularity of the oscillatory remainder
-/

@[expose] public noncomputable section

open Filter Topology Set Asymptotics

namespace GKEK.Internal.Examples.Defect

private abbrev valueBoundRemainder : ℝ → ℝ := GKEK.oscRemainder

private theorem valueBoundRemainder_norm_le_pow4 (s : ℝ) :
    ‖valueBoundRemainder s‖ ≤ (1 / 4 : ℝ) * ‖s ^ 4‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    |valueBoundRemainder s| ≤ valueBoundG s ^ 2 / 4 := remainder_bounds.1 s
    _ = s ^ 4 / 4 := by simp only [valueBoundG]; ring
    _ = (1 / 4 : ℝ) * |s ^ 4| := by
      rw [abs_of_nonneg (by positivity : 0 ≤ s ^ 4)]
      ring

private theorem valueBoundRemainder_hasDerivAt_zero :
    HasDerivAt valueBoundRemainder 0 0 := by
  have hbound : valueBoundRemainder =O[𝓝 (0 : ℝ)] fun s : ℝ => s ^ 4 := by
    rw [isBigO_iff]
    refine ⟨1 / 4, Filter.Eventually.of_forall ?_⟩
    exact valueBoundRemainder_norm_le_pow4
  have hpow : (fun s : ℝ => s ^ 4) =o[𝓝 (0 : ℝ)] fun s => s :=
    by simpa only [pow_one] using (isLittleO_pow_pow (by norm_num : 1 < 4))
  rw [hasDerivAt_iff_isLittleO]
  have hzero : valueBoundRemainder 0 = 0 := by
    simp [valueBoundRemainder, GKEK.oscRemainder]
  simpa only [hzero, sub_zero, smul_zero] using hbound.trans_isLittleO hpow

private theorem valueBoundRemainder_differentiableAt (s : ℝ) :
    DifferentiableAt ℝ valueBoundRemainder s := by
  by_cases hs : s = 0
  · subst s
    exact valueBoundRemainder_hasDerivAt_zero.differentiableAt
  · have hpow4 : DifferentiableAt ℝ (fun x : ℝ => x ^ 4) s := differentiableAt_pow 4
    have hpow2 : DifferentiableAt ℝ (fun x : ℝ => x ^ 2) s := differentiableAt_pow 2
    have hinv : DifferentiableAt ℝ (fun x : ℝ => (x ^ 2)⁻¹) s :=
      hpow2.inv (pow_ne_zero 2 hs)
    have hsin : DifferentiableAt ℝ (fun x : ℝ => Real.sin ((x ^ 2)⁻¹)) s :=
      Real.differentiableAt_sin.comp s hinv
    have hbase : DifferentiableAt ℝ
        (fun x : ℝ => x ^ 4 * Real.sin ((x ^ 2)⁻¹) / 4) s := by
      exact (hpow4.mul hsin).div_const 4
    have hEq : valueBoundRemainder =ᶠ[𝓝 s]
        (fun x : ℝ => x ^ 4 * Real.sin ((x ^ 2)⁻¹) / 4) := by
      filter_upwards [eventually_ne_nhds hs] with x hx
      simp [valueBoundRemainder, GKEK.oscRemainder, hx]
    exact hbase.congr_of_eventuallyEq hEq

private theorem valueBoundRemainder_deriv_zero : deriv valueBoundRemainder 0 = 0 :=
  valueBoundRemainder_hasDerivAt_zero.deriv

private theorem abs_le_abs_center_plus_one (x y : ℝ)
    (hy : y ∈ Icc (x - 1) (x + 1)) : |y| ≤ |x| + 1 := by
  apply abs_le.mpr
  constructor <;> have hx := abs_nonneg x <;> have hx' := neg_abs_le x <;>
    have hx'' := le_abs_self x <;> rcases hy with ⟨hyl, hyu⟩ <;> linarith

private theorem valueBoundRemainder_deriv_abs_le (x R : ℝ)
    (hR : 0 ≤ R) (hx : |x| ≤ R) :
    |deriv valueBoundRemainder x| ≤ R ^ 3 + R / 2 := by
  by_cases hzero : x = 0
  · subst x
    rw [valueBoundRemainder_deriv_zero]
    simp only [abs_zero]
    positivity
  · rw [remainder_bounds.2 x hzero]
    have hsin : |Real.sin ((x ^ 2)⁻¹)| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |Real.cos ((x ^ 2)⁻¹)| ≤ 1 := Real.abs_cos_le_one _
    have hterm₁ : |x ^ 3 * Real.sin ((x ^ 2)⁻¹)| ≤ |x| ^ 3 := by
      rw [abs_mul, abs_pow]
      calc
        |x| ^ 3 * |Real.sin ((x ^ 2)⁻¹)| ≤ |x| ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = |x| ^ 3 := by ring
    have hterm₂ : |(1 / 2 : ℝ) * x * Real.cos ((x ^ 2)⁻¹)| ≤ |x| / 2 := by
      rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      calc
        (1 / 2 : ℝ) * |x| * |Real.cos ((x ^ 2)⁻¹)| ≤ (1 / 2 : ℝ) * |x| * 1 := by
          gcongr
        _ = |x| / 2 := by ring
    have hpow : |x| ^ 3 ≤ R ^ 3 := by gcongr
    have hhalf : |x| / 2 ≤ R / 2 := by gcongr
    calc
      |x ^ 3 * Real.sin ((x ^ 2)⁻¹) - (1 / 2 : ℝ) * x * Real.cos ((x ^ 2)⁻¹)| ≤
          |x ^ 3 * Real.sin ((x ^ 2)⁻¹)| + |(1 / 2 : ℝ) * x * Real.cos ((x ^ 2)⁻¹)| :=
        abs_sub _ _
      _ ≤ |x| ^ 3 + |x| / 2 := add_le_add hterm₁ hterm₂
      _ ≤ R ^ 3 + R / 2 := add_le_add hpow hhalf

/-- Section (sec:ek-examples). The frozen oscillatory remainder is locally Lipschitz, including
across zero. -/
theorem local_lipschitz : LocallyLipschitz GKEK.oscRemainder := by
  intro x
  let R : ℝ := |x| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hM : 0 ≤ R ^ 3 + R / 2 := by positivity
  let C : NNReal := (R ^ 3 + R / 2).toNNReal
  refine ⟨C, Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  apply (convex_Icc (x - 1) (x + 1)).lipschitzOnWith_of_nnNorm_deriv_le
  · intro y hy
    exact valueBoundRemainder_differentiableAt y
  · intro y hy
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal (R ^ 3 + R / 2) hM]
    exact valueBoundRemainder_deriv_abs_le y R hR (abs_le_abs_center_plus_one x y hy)

end GKEK.Internal.Examples.Defect

end
