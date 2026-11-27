/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Compact-test integrability
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Cauchy

/-- A continuous bilinear pairing of a locally integrable function with a bounded compactly
supported test is integrable (a step in the proof of equation (ca:eq:kinetic-mollified-equation),
used in the proof of equation (ca:eq:kinetic-mollified-equation)). -/
theorem integrable_bilinear_of_compact_test {X E F : Type*}
    [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) (S : Set X) (f : X → E) (hf : LocallyIntegrableOn f S μ)
    (L : E →L[ℝ] F →L[ℝ] ℝ) (b : X → F) (hb : StronglyMeasurable b)
    (K : Set X) (hK : IsCompact K) (hKS : K ⊆ S)
    (hsupp : Function.support b ⊆ K) (B : ℝ)
    (hB : ∀ x ∈ K, ‖b x‖ ≤ B) :
    Integrable (fun x => L (f x) (b x)) μ := by
  classical
  have hfK : Integrable f (μ.restrict K) :=
    hf.integrableOn_compact_subset hKS hK
  have hbBound : ∀ x, ‖b x‖ ≤ max B 0 := by
    intro x
    by_cases hx : x ∈ K
    · exact (hB x hx).trans (le_max_left B 0)
    · have hb0 : b x = 0 := by
        by_contra hne
        exact hx (hsupp (by simpa [Function.mem_support] using hne))
      simp [hb0]
  have hmajor : Integrable (fun x => ‖L‖ * ‖f x‖ * max B 0) (μ.restrict K) :=
    (hfK.norm.const_mul ‖L‖).mul_const (max B 0)
  have htargetSM : AEStronglyMeasurable (fun x => L (f x) (b x)) (μ.restrict K) :=
    L.aestronglyMeasurable_comp₂ hfK.aestronglyMeasurable hb.aestronglyMeasurable
  have htargetK : Integrable (fun x => L (f x) (b x)) (μ.restrict K) := by
    refine Integrable.mono' hmajor htargetSM ?_
    filter_upwards with x
    calc
      ‖L (f x) (b x)‖ ≤ ‖L‖ * ‖f x‖ * ‖b x‖ := L.le_opNorm₂ (f x) (b x)
      _ ≤ ‖L‖ * ‖f x‖ * max B 0 :=
        mul_le_mul_of_nonneg_left (hbBound x) (by positivity)
  have hindicator : Integrable (K.indicator (fun x => L (f x) (b x))) μ :=
    (show IntegrableOn (fun x => L (f x) (b x)) K μ from htargetK).integrable_indicator
      hK.measurableSet
  have heq : K.indicator (fun x => L (f x) (b x)) = fun x => L (f x) (b x) := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hb0 : b x = 0 := by
        by_contra hne
        exact hx (hsupp (by simpa [Function.mem_support] using hne))
      simp [hx, hb0]
  rw [← heq]
  exact hindicator

end GKEK.Internal.Cauchy
