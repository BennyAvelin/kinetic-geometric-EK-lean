/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqTransBarrier

/-!
# Entrance estimate for the transverse barrier

Equation (sh:eq:trans-start). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace GKEK.Internal.Cusp

/-- Proves equation (sh:eq:trans-start): the positive-side force package gives the ordered
transverse integral limit, and the barrier definition gives its entrance estimate. -/
theorem cuspTransverseEntranceBound {d : ℕ} {a₀ : ℝ}
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (G W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (f : ℝ → ℝ)
    (_hconvex : ConvexOn ℝ Set.univ f) (_hnonneg : ∀ t, 0 ≤ f t) (_hzero : f 0 = 0)
    (_hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (Rtilde : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (force : CuspGeneralForceSide a₀ 1 Y₀ f G Rtilde)
    {δ₁ : ℝ} (_hδ₁ : 0 < δ₁) (_hδ₁a : δ₁ < force.controls.a₁) :
    CuspOrderedLimitZero force.controls.a₁ (fun ε δ =>
      ∫ t in Ioc 0 δ,
        (ε + force.controls.J t ^ 2) /
          (Real.sqrt (ε + f t) * (ε + force.controls.k t)) ∂volume) ∧
      ∀ ε δ K C T, 0 < ε → 0 < δ → δ < force.controls.a₁ → 0 < K → 0 ≤ T →
        ∀ y v : EuclideanSpace ℝ (Fin (d - 1)),
          cuspTransverseEnergy W y v ≤ T * ε →
          cuspTransverseBarrier W f force.controls.k force.controls.J ε K δ C 0 y v ≤
            T / K + C / K *
              ∫ t in Ioc 0 δ,
                (ε + force.controls.J t ^ 2) /
                  (Real.sqrt (ε + f t) * (ε + force.controls.k t)) ∂volume := by
  refine ⟨?_, ?_⟩
  · simpa only [one_mul] using force.transverse_integrand
  · intro ε δ K C T hε hδ hδa hK hT y v henergy
    rw [cuspTransverseBarrier, force.controls.k_zero, add_zero,
      intervalIntegral.integral_of_le hδ.le]
    have hden : 0 < K * ε := mul_pos hK hε
    have hfrac : cuspTransverseEnergy W y v / (K * ε) ≤ T / K := by
      apply (div_le_div_iff₀ hden hK).2
      calc
        cuspTransverseEnergy W y v * K ≤ (T * ε) * K :=
          mul_le_mul_of_nonneg_right henergy hK.le
        _ = T * (K * ε) := by ring
    linarith

end GKEK.Internal.Cusp

end
