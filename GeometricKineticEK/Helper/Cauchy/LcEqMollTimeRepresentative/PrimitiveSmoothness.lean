/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.SliceJetMeasurability
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smoothness of the time primitive on phase space
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem lionsContDiff_phaseTimePrimitive_on_ball {d : ℕ}
    (D : ℝ × Phase d → ℝ) (hD : Measurable D)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => D (t, x)))
    (hBound : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => D (t, y)) x‖ ≤ M t)
    (t : ℝ) (n k : ℕ) :
    ContDiffOn ℝ k (fun x : Phase d => ∫ s in Icc (0 : ℝ) t, D (s, x) ∂volume)
      (Metric.ball 0 (n : ℝ)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) t)
  let M : ℕ → ℝ → ℝ := fun i => Classical.choose (hBound n i)
  let F : Phase d → ℝ → ℝ := fun x s => D (s, x)
  let p : Phase d → ℝ → FormalMultilinearSeries ℝ (Phase d) ℝ :=
    fun x s => ftaylorSeries ℝ (fun y : Phase d => D (s, y)) x
  have hM_integrable (i : ℕ) : Integrable (M i) volume :=
    (Classical.choose_spec (hBound n i)).1
  have hM_bound (i : ℕ) : ∀ᵐ s ∂volume, ∀ x ∈ Metric.ball (0 : Phase d) (n : ℝ),
      ‖iteratedFDeriv ℝ i (fun y : Phase d => D (s, y)) x‖ ≤ M i s := by
    filter_upwards [(Classical.choose_spec (hBound n i)).2] with s hs
    intro x hx
    exact hs x (Metric.ball_subset_closedBall hx)
  have hF_meas : ∀ x ∈ Metric.ball (0 : Phase d) (n : ℝ), ∀ i : ℕ,
      (i : ℕ∞ω) ≤ (k : ℕ∞ω) →
      AEStronglyMeasurable (p x · i) μ := by
    intro x hx i hi
    have hJet : StronglyMeasurable
        (fun z : ℝ × Phase d => iteratedFDeriv ℝ i
          (fun y : Phase d => D (z.1, y)) z.2) :=
      lionsStronglyMeasurable_phaseSliceIteratedFDeriv D hD i
        (fun s => (hSmooth s).of_le (by simp))
    have hSection : StronglyMeasurable
        (fun s : ℝ => iteratedFDeriv ℝ i (fun y : Phase d => D (s, y)) x) := by
      have hMap : Measurable (fun s : ℝ => (s, x)) := by fun_prop
      have hComp := hJet.comp_measurable hMap
      convert hComp using 1
      rfl
    change AEStronglyMeasurable
      (fun s : ℝ => iteratedFDeriv ℝ i (fun y : Phase d => D (s, y)) x) μ
    exact hSection.aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂μ, ∀ x ∈ Metric.ball (0 : Phase d) (n : ℝ),
      ∀ i : ℕ, (i : ℕ∞ω) ≤ (k : ℕ∞ω) → ‖p x s i‖ ≤ M i s := by
    have hAll : ∀ᵐ s ∂volume, ∀ i : ℕ, i ≤ k →
        ∀ x ∈ Metric.ball (0 : Phase d) (n : ℝ),
          ‖iteratedFDeriv ℝ i (fun y : Phase d => D (s, y)) x‖ ≤ M i s := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i ≤ k
      · filter_upwards [hM_bound i] with s hs
        intro hi' x hx
        exact hs x hx
      · filter_upwards with s
        intro hi'
        exact (hi hi').elim
    filter_upwards [ae_restrict_of_ae hAll] with s hs
    intro x hx i hi
    have hik : i ≤ k := by exact_mod_cast hi
    simpa [p, ftaylorSeries] using hs i hik x hx
  have h_bound_integrable : ∀ i : ℕ, i ≤ k → Integrable (M i) μ := by
    intro i hi
    exact (hM_integrable i).restrict
  have h_diff : ∀ᵐ s ∂μ,
      HasFTaylorSeriesUpToOn k (F · s) (p · s) (Metric.ball (0 : Phase d) (n : ℝ)) := by
    filter_upwards with s
    have hTaylor := (hSmooth s).ftaylorSeries
    exact hTaylor.hasFTaylorSeriesUpToOn (Metric.ball 0 (n : ℝ)) |>.of_le
      (by simp)
  have hTaylorIntegral :=
    hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := μ) (s := Metric.ball (0 : Phase d) (n : ℝ))
      (F := F) (p := p) (bound := fun i s => M i s)
      (Metric.isOpen_ball)
      hF_meas h_bound (fun i hi => h_bound_integrable i (by exact_mod_cast hi)) h_diff
  have hCont := hTaylorIntegral.contDiffOn
  change ContDiffOn ℝ k
    (fun x : Phase d => ∫ s, D (s, x) ∂μ) (Metric.ball 0 (n : ℝ)) at hCont
  simpa [μ] using hCont

/-- The time representative step in the proof of the mollified equation through the initial time:
integrating a jointly measurable, phase-smooth field over a bounded time interval preserves
smoothness in the phase variable under local integrable majorants for every spatial derivative. -/
theorem lionsContDiff_phaseTimePrimitive {d : ℕ}
    (D : ℝ × Phase d → ℝ) (hD : Measurable D)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => D (t, x)))
    (hBound : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => D (t, y)) x‖ ≤ M t)
    (t : ℝ) :
    ContDiff ℝ ∞ (fun x : Phase d => ∫ s in Icc (0 : ℝ) t, D (s, x) ∂volume) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rw [contDiffAt_infty]
  intro k
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ Metric.ball (0 : Phase d) (n : ℝ) := by
    simpa [Metric.mem_ball] using hn
  have hlocal := lionsContDiff_phaseTimePrimitive_on_ball D hD hSmooth hBound t n k
  exact hlocal.contDiffAt (Metric.isOpen_ball.mem_nhds hx)

end GKEK.Internal.Cauchy
