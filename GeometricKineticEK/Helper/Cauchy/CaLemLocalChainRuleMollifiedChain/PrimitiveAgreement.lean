/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.CommonSliceEquality
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Primitive agreement for mollified time representatives
-/

@[expose] public noncomputable section

open MeasureTheory Set intervalIntegral
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule), following the
mollified-chain proof: a distributional time identity and vanishing to the left of `a₀` identify `A`
almost everywhere with the primitive of `B`, simultaneously at every phase point. -/
theorem localChainMollifiedPrimitive_agrees {d : ℕ}
    (A B : ℝ × Phase d → ℝ)
    (hContA : ∀ t, Continuous (fun x : Phase d => A (t, x)))
    (hAi : ∀ x, Integrable (fun t => A (t, x)) volume)
    (hBi : ∀ x, Integrable (fun t => B (t, x)) volume)
    (hTest : ∀ x (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      (∫ t, -(deriv θ t * A (t, x)) ∂volume) = ∫ t, θ t * B (t, x) ∂volume)
    (a₀ : ℝ)
    (hLeft : ∀ t < a₀, ∀ x, A (t, x) = 0 ∧ B (t, x) = 0)
    (hContV : ∀ t, Continuous (fun x : Phase d =>
      ∫ τ in a₀..t, B (τ, x) ∂volume)) :
    ∀ᵐ t ∂volume, ∀ x,
      (∫ τ in a₀..t, B (τ, x) ∂volume) = A (t, x) := by
  have hSlice (x : Phase d) :
      (fun t => A (t, x)) =ᵐ[volume]
        (fun t => ∫ τ in a₀..t, B (τ, x) ∂volume) := by
    have hALoc : LocallyIntegrableOn (fun t => A (t, x)) Set.univ volume := by
      rw [locallyIntegrableOn_univ]
      exact (hAi x).locallyIntegrable
    have hBLoc : LocallyIntegrableOn (fun t => B (t, x)) Set.univ volume := by
      rw [locallyIntegrableOn_univ]
      exact (hBi x).locallyIntegrable
    have hWeak : TauCeti.HasWeakLineDerivOn volume ⊤
        (fun t => A (t, x)) (fun t => B (t, x)) 1 := by
      apply (TauCeti.hasWeakLineDerivOn_iff hALoc hBLoc).2
      intro θ hθ hθcompact hθsupport
      have hpair := hTest x θ hθ hθcompact
      have hneg := congrArg (fun y : ℝ => -y) hpair
      have hderiv :
          (∫ t, deriv θ t * A (t, x) ∂volume) =
            -(∫ t, θ t * B (t, x) ∂volume) := by
        simpa only [MeasureTheory.integral_neg, neg_neg] using hneg
      simpa only [TauCeti.lineDeriv_one, one_smul, smul_eq_mul] using hderiv
    obtain ⟨c, hc⟩ := hWeak.exists_ae_eq_add_intervalIntegral_top a₀
    have hPrimitiveLeft (t : ℝ) (ht : t < a₀) :
        (∫ τ in a₀..t, B (τ, x) ∂volume) = 0 := by
      have hzero : ∀ᵐ τ ∂volume, τ ∈ uIoc a₀ t → B (τ, x) = 0 := by
        filter_upwards [volume.ae_ne a₀] with τ hτa hτ
        have hτ' : τ ∈ Ioc t a₀ := by
          simpa only [uIoc_of_ge ht.le] using hτ
        exact (hLeft τ (lt_of_le_of_ne hτ'.2 hτa) x).2
      exact intervalIntegral.integral_zero_ae hzero
    have hcZero : c = 0 := by
      have hcLeft : ∀ᵐ t ∂volume, t < a₀ → c = 0 := by
        filter_upwards [hc] with t ht hta
        have hA := (hLeft t hta x).1
        have hP := hPrimitiveLeft t hta
        rw [hA, hP] at ht
        linarith
      have hcLeftRestr : ∀ᵐ t ∂(volume.restrict (Iio a₀)), c = 0 := by
        filter_upwards [ae_restrict_of_ae hcLeft, ae_restrict_mem measurableSet_Iio]
          with t ht hc
        exact ht hc
      have hIio : volume (Iio a₀) ≠ 0 :=
        isOpen_Iio.measure_ne_zero volume ⟨a₀ - 1, sub_lt_self _ zero_lt_one⟩
      obtain ⟨t, ht, htc⟩ :=
        Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) (s := Iio a₀)
          hIio hcLeftRestr
      exact htc
    filter_upwards [hc] with t ht
    simpa [hcZero] using ht
  let V : ℝ × Phase d → ℝ := fun z => ∫ τ in a₀..z.1, B (τ, z.2) ∂volume
  have hEq : ∀ x : Phase d, (fun t => V (t, x)) =ᵐ[volume] (fun t => A (t, x)) := by
    intro x
    exact (hSlice x).symm
  have hCont : ∀ᵐ t ∂volume,
      Continuous (fun x : Phase d => V (t, x)) ∧
        Continuous (fun x : Phase d => A (t, x)) := by
    filter_upwards [] with t
    exact ⟨hContV t, hContA t⟩
  exact lionsAe_eq_allPhasePoints volume V A hCont hEq

end GKEK.Internal.Cauchy

end
