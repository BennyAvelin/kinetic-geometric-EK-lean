/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Integrability of the weighted longitudinal derivative
-/

@[expose] public section

open MeasureTheory
open scoped Topology

namespace GKEK.Internal.Diffusive

/-- A step in the proof of equation (cp:eq:kinetic-cs-path-mass), supporting the defect integral and
the path-mass estimate. A continuous weight times the absolute longitudinal derivative of a locally
Lipschitz function is integrable on every bounded product set. -/
theorem kineticCsWeightedLongitudinalDerivativeIntegrable {m : ℕ}
    {A : Set ℝ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hAbdd : Bornology.IsBounded A) (hYbdd : Bornology.IsBounded Y)
    (F : ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hF : Continuous F)
    (hR : LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin m) => R c.1 c.2)) :
    IntegrableOn (fun c => F c * |deriv (fun t => R t c.2) c.1|) (A ×ˢ Y) volume := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨r, hr, hprodBall⟩ := (hAbdd.prod hYbdd).subset_ball_lt 0 (0 : ℝ × E)
  let K : Set (ℝ × E) := Metric.closedBall 0 r
  let K' : Set (ℝ × E) := Metric.closedBall 0 (r + 1)
  have hrpos : 0 < r := hr
  have hprodK : A ×ˢ Y ⊆ K := hprodBall.trans Metric.ball_subset_closedBall
  have hKcompact : IsCompact K := isCompact_closedBall _ _
  have hK'compact : IsCompact K' := isCompact_closedBall _ _
  have hKinterior : K ⊆ interior K' := by
    intro c hc
    apply Metric.ball_subset_interior_closedBall
    apply Metric.mem_ball.mpr
    have hc' : dist (0 : ℝ × E) c ≤ r := by
      simpa [K] using hc
    calc
      dist c 0 = dist 0 c := dist_comm _ _
      _ ≤ r := hc'
      _ < r + 1 := by linarith
  have hRloc : LocallyLipschitzOn K' (fun c : ℝ × E => R c.1 c.2) := by
    exact hR.locallyLipschitzOn.mono (Set.subset_univ _)
  obtain ⟨C, hClip⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK'compact hRloc
  have hClipInterior : LipschitzOnWith C (fun c : ℝ × E => R c.1 c.2) (interior K') :=
    hClip.mono interior_subset
  let derivR : ℝ × E → ℝ := fun c => deriv (fun t => R t c.2) c.1
  have hderivMeas : Measurable derivR := by
    let S : E → ℝ → ℝ := fun y t => R t y
    have hScont : Continuous S.uncurry := by
      change Continuous (fun p : E × ℝ => R p.2 p.1)
      exact hR.continuous.comp continuous_swap
    have h := (measurable_deriv_with_param (𝕜 := ℝ) hScont).comp
      continuous_swap.measurable
    simpa [derivR, S, Function.comp_def] using h
  have hFbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ c ∈ K, |F c| ≤ M := by
    have hKnonempty : K.Nonempty := by
      refine ⟨0, ?_⟩
      simp [K, hrpos.le]
    obtain ⟨c₀, hc₀, hmax⟩ :=
      hKcompact.exists_isMaxOn hKnonempty (continuous_abs.comp hF).continuousOn
    refine ⟨|F c₀|, abs_nonneg _, ?_⟩
    intro c hc
    exact hmax hc
  obtain ⟨M, hMnonneg, hMbound⟩ := hFbound
  have hderivBound : ∀ c ∈ K, |deriv (fun t => R t c.2) c.1| ≤ C := by
    intro c hc
    let S : Set ℝ := {t | (t, c.2) ∈ interior K'}
    have hcS : c.1 ∈ S := hKinterior hc
    have hSopen : IsOpen S := by
      apply isOpen_interior.preimage
      exact (continuous_id.prodMk continuous_const)
    have hSnhds : S ∈ 𝓝 c.1 := hSopen.mem_nhds hcS
    have hline : LipschitzOnWith C (fun t : ℝ => R t c.2) S := by
      intro t ht u hu
      have htu := hClipInterior ht hu
      simpa [Prod.edist_eq] using htu
    have hbound := norm_deriv_le_of_lipschitzOn hSnhds hline
    simpa [Real.norm_eq_abs] using hbound
  let f : ℝ × E → ℝ := fun c => F c * |derivR c|
  have habsMeas : Measurable (fun c => |derivR c|) :=
    continuous_abs.measurable.comp hderivMeas
  have hfmeas : Measurable f := hF.measurable.mul habsMeas
  have hfbdd : ∀ c ∈ K, ‖f c‖ ≤ M * C := by
    intro c hc
    have hFc := hMbound c hc
    have hDc := hderivBound c hc
    calc
      ‖f c‖ = |F c| * |derivR c| := by
        simp [f, Real.norm_eq_abs, abs_abs]
      _ ≤ M * C := mul_le_mul hFc hDc (abs_nonneg _) hMnonneg
  have hfbddAE : ∀ᵐ c ∂(volume.restrict K), ‖f c‖ ≤ M * C := by
    rw [ae_restrict_iff' hKcompact.isClosed.measurableSet]
    exact ae_of_all volume fun c hc => hfbdd c hc
  have hfK : IntegrableOn f K volume :=
    Measure.integrableOn_of_bounded hKcompact.measure_lt_top.ne hfmeas.aestronglyMeasurable
      hfbddAE
  exact hfK.mono_set hprodK

end GKEK.Internal.Diffusive
