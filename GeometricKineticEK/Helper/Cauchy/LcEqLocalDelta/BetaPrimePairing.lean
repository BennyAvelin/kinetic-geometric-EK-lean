/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrability of the localized beta-prime pairing -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff NNReal

namespace GKEK.Internal.Cauchy

private theorem localDeltaBetaPrimeLipschitz {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    LipschitzOnWith 1 (deriv β) Set.univ := by
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖deriv (deriv β) x‖₊ ≤ (1 : ℝ≥0) := by
    intro x _
    apply NNReal.coe_le_coe.mp
    change ‖deriv (deriv β) x‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hβ'' x).1], (hβ'' x).2⟩
  exact Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ => (hβ.differentiable_deriv_two).differentiableAt)
    hbound convex_univ

private theorem localDeltaBetaPrimeAbs {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |deriv β x| ≤ |x| := by
  have h := (localDeltaBetaPrimeLipschitz hβ hβ'').dist_le_mul x (by simp) 0 (by simp)
  simpa [Real.dist_eq, hβ'0] using h

/-- A step in the proof of the localized identity for smooth phase slices (proof of): compact
support of the cutoff and the bound `|β′(x)| ≤ |x|` make the localized source pairing integrable. -/
theorem lionsLocalDeltaBetaPrimePairing {d : ℕ}
    (τ : Measure ℝ) [SFinite τ] (μ : Measure (Phase d)) [SFinite μ]
    (χ : Phase d → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (v b : ℝ × Phase d → ℝ)
    (hv : MemLp v 2 (τ.prod (μ.restrict (tsupport χ))))
    (hb : MemLp b 2 (τ.prod (μ.restrict (tsupport χ)))) :
    Integrable (fun z => χ z.2 * deriv β (v z) * b z) (τ.prod μ) := by
  let K : Set (Phase d) := tsupport χ
  let μK : Measure (ℝ × Phase d) := τ.prod (μ.restrict K)
  obtain ⟨Cχ, hCχ⟩ :=
    (continuous_norm.comp hχ).bounded_above_of_compact_support hχc.norm
  have hCχ_nonneg : 0 ≤ Cχ :=
    (abs_nonneg (χ 0)).trans (by simpa using hCχ 0)
  have hβ'cont : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have haem : AEStronglyMeasurable
      (fun z : ℝ × Phase d => χ z.2 * deriv β (v z)) μK := by
    exact ((hχ.comp continuous_snd).aestronglyMeasurable).mul
      (hβ'cont.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  have ha : MemLp (fun z : ℝ × Phase d => χ z.2 * deriv β (v z)) 2 μK :=
    MemLp.of_le_mul hv haem (Filter.Eventually.of_forall fun z => by
      calc
        ‖χ z.2 * deriv β (v z)‖ = ‖χ z.2‖ * ‖deriv β (v z)‖ := norm_mul _ _
        _ ≤ Cχ * ‖v z‖ := by
          apply mul_le_mul (by simpa using hCχ z.2) ?_ (norm_nonneg _) hCχ_nonneg
          simpa [Real.norm_eq_abs] using localDeltaBetaPrimeAbs hβ hβ'0 hβ'' (v z))
  have hb' : MemLp b 2 μK := by
    simpa [μK, K] using hb
  have hproduct : Integrable
      (fun z : ℝ × Phase d => χ z.2 * deriv β (v z) * b z) μK := by
    exact ha.integrable_mul hb'
  have hproductOn : IntegrableOn
      (fun z : ℝ × Phase d => χ z.2 * deriv β (v z) * b z)
      (Set.univ ×ˢ K) (τ.prod μ) := by
    change Integrable
      (fun z : ℝ × Phase d => χ z.2 * deriv β (v z) * b z)
      ((τ.prod μ).restrict (Set.univ ×ˢ K))
    rw [← Measure.prod_restrict (μ := τ) (ν := μ) Set.univ K]
    simpa [μK] using hproduct
  exact hproductOn.integrable_of_forall_notMem_eq_zero (fun z hz => by
    have hzK : z.2 ∉ K := by
      intro hzK
      exact hz ⟨Set.mem_univ _, hzK⟩
    have hχz : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport (by simpa [K] using hzK)
    simp [hχz])

end GKEK.Internal.Cauchy

end
