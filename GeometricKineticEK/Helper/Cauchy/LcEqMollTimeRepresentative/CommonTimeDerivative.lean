/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.CompactSliceIntegrability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# A common time derivative for compact phase slices
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace GKEK.Internal.Cauchy

private instance instCauchyLionsAeHasDerivAtCompactBall {d n : ℕ} :
    CompactSpace {x : Phase d // x ∈ Metric.closedBall (0 : Phase d) (n : ℝ)} :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Phase d) (n : ℝ))

private instance instCauchyLionsAeHasDerivAtNonemptyBall {d n : ℕ} :
    Nonempty {x : Phase d // x ∈ Metric.closedBall (0 : Phase d) (n : ℝ)} :=
  ⟨⟨0, by simp [Metric.mem_closedBall]⟩⟩

/-- The time representative step in the proof of the mollified equation through the initial time:
outside one null set of times, the time primitive of a measurable phase field with continuous slices
has derivative equal to the field at every phase point. -/
theorem lionsAe_hasDerivAt_phaseTimePrimitive {d : ℕ}
    (D : ℝ × Phase d → ℝ) (hD : Measurable D)
    (hContinuous : ∀ t, Continuous (fun x : Phase d => D (t, x)))
    (hBound : ∀ n : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖D (t, x)‖ ≤ M t) :
    ∀ᵐ t ∂volume, 0 < t → ∀ x : Phase d,
      HasDerivAt (fun s => ∫ τ in Icc (0 : ℝ) s, D (τ, x) ∂volume) (D (t, x)) t := by
  classical
  let K (n : ℕ) := {x : Phase d // x ∈ Metric.closedBall (0 : Phase d) (n : ℝ)}
  let F (n : ℕ) (t : ℝ) : ContinuousMap (K n) ℝ :=
    ⟨fun x => D (t, x), (hContinuous t).comp continuous_subtype_val⟩
  have hEval (n : ℕ) (x : K n) : Measurable (fun t : ℝ => F n t x) := by
    change Measurable (fun t : ℝ => D (t, (x : Phase d)))
    exact hD.comp (continuous_id.prodMk continuous_const).measurable
  have hIntegrable (n : ℕ) : Integrable (F n) volume := by
    obtain ⟨M, hM, hBoundM⟩ := hBound n
    apply lionsIntegrable_continuousMap_of_eval (F n) (hEval n) M hM
    filter_upwards [hBoundM] with t ht
    intro x
    exact ht x x.property
  have hDerivative (n : ℕ) :
      ∀ᵐ t ∂volume, ∀ c : ℝ,
        HasDerivAt (fun s => ∫ τ in c..s, F n τ ∂volume) (F n t) t := by
    have hLocal : LocallyIntegrable (F n) volume := (hIntegrable n).locallyIntegrable
    exact LocallyIntegrable.ae_hasDerivAt_integral hLocal
  have hAll : ∀ᵐ t ∂volume, ∀ n : ℕ, ∀ x : K n, 0 < t →
      HasDerivAt (fun s => ∫ τ in Icc (0 : ℝ) s, D (τ, x)) (D (t, x)) t := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hDerivative n] with t ht
    intro x htpos
    let L : ContinuousMap (K n) ℝ →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    have hEvalDerivative :
        HasDerivAt (fun s => L (∫ τ in (0 : ℝ)..s, F n τ ∂volume)) (L (F n t)) t := by
      simpa [Function.comp_def] using (L.hasFDerivAt.comp t (ht 0)).hasDerivAt
    have hIntegralComm (s : ℝ) :
        L (∫ τ in (0 : ℝ)..s, F n τ ∂volume) =
          ∫ τ in (0 : ℝ)..s, D (τ, x) ∂volume := by
      rw [← L.intervalIntegral_comp_comm (hIntegrable n).intervalIntegrable]
      simp [L, F]
    have hScalarDerivative :
        HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, D (τ, x) ∂volume) (L (F n t)) t :=
      hEvalDerivative.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => (hIntegralComm s).symm)
    have hEvalValue : L (F n t) = D (t, x) := by simp [L, F]
    rw [hEvalValue] at hScalarDerivative
    have hIccEq :
        (fun s : ℝ => ∫ τ in Icc (0 : ℝ) s, D (τ, x) ∂volume) =ᶠ[𝓝 t]
          (fun s => ∫ τ in (0 : ℝ)..s, D (τ, x) ∂volume) := by
      filter_upwards [eventually_gt_nhds htpos] with s hs
      rw [intervalIntegral.integral_of_le hs.le, ← integral_Icc_eq_integral_Ioc]
    exact hScalarDerivative.congr_of_eventuallyEq hIccEq
  filter_upwards [hAll] with t ht htpos
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt hn
  exact ht n ⟨x, hx⟩ htpos

end GKEK.Internal.Cauchy

end
