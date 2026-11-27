/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polynomial coefficient bound for the path-access error

A step in the proof of equation (cp:eq:kinetic-cs-path-access-error). -/

@[expose] public section

namespace GKEK.Internal.Diffusive

private lemma coeffBoundSqrtRatio {d : ℕ} {c₀ V ε J Z : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hJ : 0 ≤ J) (hJV : J ≤ V) (hZ : c₀ * ε ^ (2 * d - 1) ≤ Z) :
    Real.sqrt (J / Z) ≤ Real.sqrt V / (Real.sqrt c₀ * ε ^ d) := by
  have hpow : ε ^ (2 * d) ≤ ε ^ (2 * d - 1) :=
    pow_le_pow_of_le_one hε.le hε1 (Nat.sub_le _ _)
  have hZ' : c₀ * ε ^ (2 * d) ≤ Z := (mul_le_mul_of_nonneg_left hpow hc₀.le).trans hZ
  have hpos : 0 < c₀ * ε ^ (2 * d) := by positivity
  have hV : 0 ≤ V := hJ.trans hJV
  have hdiv : J / Z ≤ V / (c₀ * ε ^ (2 * d)) :=
    (div_le_div_of_nonneg_right hJV (hpos.trans_le hZ').le).trans
      (div_le_div_of_nonneg_left hV hpos hZ')
  have hroot : Real.sqrt (c₀ * ε ^ (2 * d)) = Real.sqrt c₀ * ε ^ d := by
    rw [Real.sqrt_mul hc₀.le, pow_mul', Real.sqrt_sq (by positivity)]
  calc Real.sqrt (J / Z) ≤ Real.sqrt (V / (c₀ * ε ^ (2 * d))) := Real.sqrt_le_sqrt hdiv
    _ = Real.sqrt V / (Real.sqrt c₀ * ε ^ d) := by rw [Real.sqrt_div hV, hroot]

private lemma coeffBoundRpow {d : ℕ} {N ε : ℝ} (hε : 0 < ε) :
    ε ^ (-(N + (d : ℝ) + 2)) = ε ^ (-N) * ((ε ^ d)⁻¹ * (ε⁻¹ * ε⁻¹)) := by
  have h1 : -(N + (d : ℝ) + 2) = -N + (-(d : ℝ) + (-1 + -1)) := by ring
  rw [h1, Real.rpow_add hε, Real.rpow_add hε, Real.rpow_add hε, Real.rpow_neg hε.le (d : ℝ),
    Real.rpow_natCast, Real.rpow_neg_one]

/-- A step in the proof of equation (cp:eq:kinetic-cs-path-access-error): the scalar coefficient
`D √(J/Z) δ^{-N} / L / δ` is bounded by `C ε^{-(N+d+2)}` with `C` depending only on the fixed data,
once `ε ≤ δ`, `J ≤ V`, `L ≳ ε` and `Z ≳ ε^{2d-1}`. -/
theorem kineticCsPathAccessCoefficientBound (d : ℕ) (D V c₀ N : ℝ) (hD : 0 ≤ D)
    (hc₀ : 0 < c₀) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (ε δ L J Z : ℝ), 0 < ε → ε ≤ 1 → ε ≤ δ → 0 ≤ J → J ≤ V →
      (c₀ / 2) * ε ≤ L → c₀ * ε ^ (2 * d - 1) ≤ Z →
        D * Real.sqrt (J / Z) * δ ^ (-N) / L / δ ≤ C * ε ^ (-(N + (d : ℝ) + 2)) := by
  set K : ℝ := 2 * D * Real.sqrt V / (c₀ * Real.sqrt c₀) with hK
  have hsc : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  refine ⟨max 1 K, lt_max_of_lt_left one_pos, ?_⟩
  intro ε δ L J Z hε hε1 hεδ hJ hJV hL hZ
  have hδ : 0 < δ := hε.trans_le hεδ
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hsq := coeffBoundSqrtRatio (d := d) hc₀ hε hε1 hJ hJV hZ
  have hδN : δ ^ (-N) ≤ ε ^ (-N) := Real.rpow_le_rpow_of_nonpos hε hεδ (by linarith)
  have hLinv : L⁻¹ ≤ 2 / (c₀ * ε) := by
    have : L⁻¹ ≤ ((c₀ / 2) * ε)⁻¹ := inv_anti₀ (by positivity) hL
    calc L⁻¹ ≤ ((c₀ / 2) * ε)⁻¹ := this
      _ = 2 / (c₀ * ε) := by field_simp
  have hδinv : δ⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hεδ
  have hKnn : 0 ≤ K := by positivity
  have hmain : D * Real.sqrt (J / Z) * δ ^ (-N) / L / δ ≤ K * ε ^ (-(N + (d : ℝ) + 2)) := by
    have e1 : D * Real.sqrt (J / Z) * δ ^ (-N) / L / δ
        = (D * Real.sqrt (J / Z)) * δ ^ (-N) * L⁻¹ * δ⁻¹ := by ring
    rw [e1, coeffBoundRpow hε]
    have hεd : 0 < ε ^ d := by positivity
    have h1 : D * Real.sqrt (J / Z) ≤ D * (Real.sqrt V / (Real.sqrt c₀ * ε ^ d)) :=
      mul_le_mul_of_nonneg_left hsq hD
    have h2 := mul_le_mul h1 hδN (by positivity) (by positivity)
    have h3 := mul_le_mul h2 hLinv (by positivity) (by positivity)
    have h4 := mul_le_mul h3 hδinv (by positivity) (by positivity)
    refine h4.trans_eq ?_
    rw [hK]
    field_simp
  calc _ ≤ K * ε ^ (-(N + (d : ℝ) + 2)) := hmain
    _ ≤ max 1 K * ε ^ (-(N + (d : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end GKEK.Internal.Diffusive
