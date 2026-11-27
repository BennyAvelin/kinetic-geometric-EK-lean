/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.CommonTimeDerivative
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time primitive for the mollified local chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace GKEK.Internal.Cauchy

private instance instCauchyLocalChainPrimitiveTimeCompactBall {d n : ℕ} :
    CompactSpace {x : Phase d // x ∈ Metric.closedBall (0 : Phase d) (n : ℝ)} :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Phase d) (n : ℝ))

private instance instCauchyLocalChainPrimitiveTimeNonemptyBall {d n : ℕ} :
    Nonempty {x : Phase d // x ∈ Metric.closedBall (0 : Phase d) (n : ℝ)} :=
  ⟨⟨0, by simp [Metric.mem_closedBall]⟩⟩

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): the time primitive
based at any real time has one common full-measure set of differentiability times for all phase
points, satisfies the interval fundamental theorem, and has integrable time sections. -/
theorem localChainMollifiedPrimitive_time {d : ℕ}
    (B : ℝ × Phase d → ℝ) (hB : Measurable B)
    (hContinuous : ∀ t, Continuous (fun x : Phase d => B (t, x)))
    (hBound : ∀ n : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖B (t, x)‖ ≤ M t)
    (a₀ : ℝ) :
    let v := (fun z : ℝ × Phase d => ∫ t in a₀..z.1, B (t, z.2) ∂volume)
    (∃ S : Set ℝ, volume Sᶜ = 0 ∧ ∀ t ∈ S, ∀ x,
      HasDerivAt (fun s => v (s, x)) (B (t, x)) t) ∧
    (∀ (x : Phase d) (a b : ℝ), a ≤ b →
      ContinuousOn (fun t => v (t, x)) (Icc a b) ∧
      IntervalIntegrable (fun t => B (t, x)) volume a b ∧
      v (b, x) = v (a, x) + ∫ t in Icc a b, B (t, x) ∂volume) ∧
    (∀ x, Integrable (fun t => B (t, x)) volume) := by
  classical
  let v : ℝ × Phase d → ℝ := fun z => ∫ t in a₀..z.1, B (t, z.2) ∂volume
  change
    (∃ S : Set ℝ, volume Sᶜ = 0 ∧ ∀ t ∈ S, ∀ x,
      HasDerivAt (fun s => v (s, x)) (B (t, x)) t) ∧
    (∀ (x : Phase d) (a b : ℝ), a ≤ b →
      ContinuousOn (fun t => v (t, x)) (Icc a b) ∧
      IntervalIntegrable (fun t => B (t, x)) volume a b ∧
      v (b, x) = v (a, x) + ∫ t in Icc a b, B (t, x) ∂volume) ∧
    (∀ x, Integrable (fun t => B (t, x)) volume)
  let K (n : ℕ) := {x : Phase d // x ∈ Metric.closedBall (0 : Phase d) (n : ℝ)}
  let F (n : ℕ) (t : ℝ) : ContinuousMap (K n) ℝ :=
    ⟨fun x => B (t, x), (hContinuous t).comp continuous_subtype_val⟩
  have hEval (n : ℕ) (x : K n) : Measurable (fun t : ℝ => F n t x) := by
    change Measurable (fun t : ℝ => B (t, (x : Phase d)))
    exact hB.comp (continuous_id.prodMk continuous_const).measurable
  have hMapIntegrable (n : ℕ) : Integrable (F n) volume := by
    obtain ⟨M, hM, hBoundM⟩ := hBound n
    apply lionsIntegrable_continuousMap_of_eval (F n) (hEval n) M hM
    filter_upwards [hBoundM] with t ht
    intro x
    exact ht x x.property
  have hDerivative (n : ℕ) :
      ∀ᵐ t ∂volume, ∀ c : ℝ,
        HasDerivAt (fun s => ∫ τ in c..s, F n τ ∂volume) (F n t) t := by
    have hLocal : LocallyIntegrable (F n) volume := (hMapIntegrable n).locallyIntegrable
    exact LocallyIntegrable.ae_hasDerivAt_integral hLocal
  have hAll : ∀ᵐ t ∂volume, ∀ n : ℕ, ∀ x : K n,
      HasDerivAt (fun s => ∫ τ in a₀..s, B (τ, x)) (B (t, x)) t := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hDerivative n] with t ht
    intro x
    let L : ContinuousMap (K n) ℝ →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    have hEvalDerivative :
        HasDerivAt (fun s => L (∫ τ in a₀..s, F n τ ∂volume)) (L (F n t)) t := by
      simpa [Function.comp_def] using (L.hasFDerivAt.comp t (ht a₀)).hasDerivAt
    have hIntegralComm (s : ℝ) :
        L (∫ τ in a₀..s, F n τ ∂volume) =
          ∫ τ in a₀..s, B (τ, x) ∂volume := by
      rw [← L.intervalIntegral_comp_comm (hMapIntegrable n).intervalIntegrable]
      simp [L, F]
    have hScalarDerivative :
        HasDerivAt (fun s => ∫ τ in a₀..s, B (τ, x) ∂volume) (L (F n t)) t :=
      hEvalDerivative.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => (hIntegralComm s).symm)
    have hEvalValue : L (F n t) = B (t, x) := by simp [L, F]
    rw [hEvalValue] at hScalarDerivative
    exact hScalarDerivative
  have hEvery : ∀ᵐ t ∂volume, ∀ x : Phase d,
      HasDerivAt (fun s => v (s, x)) (B (t, x)) t := by
    filter_upwards [hAll] with t ht
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    have hx : x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt hn
    simpa [v] using ht n ⟨x, hx⟩
  have hFirst :
      ∃ S : Set ℝ, volume Sᶜ = 0 ∧ ∀ t ∈ S, ∀ x,
        HasDerivAt (fun s => v (s, x)) (B (t, x)) t := by
    refine ⟨{t | ∀ x, HasDerivAt (fun s => v (s, x)) (B (t, x)) t}, ?_, ?_⟩
    · have hNull := ae_iff.mp hEvery
      calc
        volume ({t | ∀ x, HasDerivAt (fun s => v (s, x)) (B (t, x)) t}ᶜ) =
            volume {t | ¬ ∀ x, HasDerivAt (fun s => v (s, x)) (B (t, x)) t} := by
          congr 1
        _ = 0 := hNull
    · intro t ht x
      exact ht x
  have hScalarIntegrable (x : Phase d) : Integrable (fun t : ℝ => B (t, x)) volume := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    have hx : x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt hn
    obtain ⟨M, hM, hBoundM⟩ := hBound n
    have hMeas : AEStronglyMeasurable (fun t : ℝ => B (t, x)) volume :=
      (hB.comp (continuous_id.prodMk continuous_const).measurable).aestronglyMeasurable
    apply hM.mono' hMeas
    filter_upwards [hBoundM] with t ht
    have hMnonneg : 0 ≤ M t := le_trans (norm_nonneg _) (ht x hx)
    simpa [Real.norm_eq_abs, abs_of_nonneg hMnonneg] using ht x hx
  have hSecond :
      ∀ (x : Phase d) (a b : ℝ), a ≤ b →
        ContinuousOn (fun t => v (t, x)) (Icc a b) ∧
        IntervalIntegrable (fun t => B (t, x)) volume a b ∧
        v (b, x) = v (a, x) + ∫ t in Icc a b, B (t, x) ∂volume := by
    intro x a b hab
    have hInt := hScalarIntegrable x
    have hInterval : IntervalIntegrable (fun t => B (t, x)) volume a b :=
      hInt.intervalIntegrable
    have hCont : ContinuousOn (fun t => v (t, x)) (Icc a b) := by
      have hCont' := intervalIntegral.continuousOn_primitive_interval' hInterval
        (a := a) left_mem_uIcc
      have hBaseCont : ContinuousOn (fun t => ∫ s in a..t, B (s, x) ∂volume)
          (Icc a b) := by
        simpa [uIcc_of_le hab] using hCont'
      have hDecomp (t : ℝ) :
          v (t, x) = (∫ s in a₀..a, B (s, x) ∂volume) +
            ∫ s in a..t, B (s, x) ∂volume := by
        change (∫ s in a₀..t, B (s, x) ∂volume) = _
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hInt.intervalIntegrable) (hInt.intervalIntegrable)]
      have hContSum : ContinuousOn
          (fun t => (∫ s in a₀..a, B (s, x) ∂volume) +
            ∫ s in a..t, B (s, x) ∂volume) (Icc a b) :=
        continuousOn_const.add hBaseCont
      exact hContSum.congr fun t ht => hDecomp t
    have hEndpoint :
        v (b, x) - v (a, x) = ∫ t in Icc a b, B (t, x) ∂volume := by
      have hSplit := intervalIntegral.integral_interval_sub_left
        (a := a₀) (b := b) (c := a)
        (hInt.intervalIntegrable) (hInt.intervalIntegrable)
      have hIcc :
          (∫ t in a..b, B (t, x) ∂volume) =
            ∫ t in Icc a b, B (t, x) ∂volume := by
        rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      change
        (∫ t in a₀..b, B (t, x) ∂volume) -
          ∫ t in a₀..a, B (t, x) ∂volume =
          ∫ t in Icc a b, B (t, x) ∂volume
      rw [← hIcc]
      exact hSplit
    refine ⟨hCont, hInterval, ?_⟩
    linarith [hEndpoint]
  exact ⟨hFirst, hSecond, hScalarIntegrable⟩

end GKEK.Internal.Cauchy

end
