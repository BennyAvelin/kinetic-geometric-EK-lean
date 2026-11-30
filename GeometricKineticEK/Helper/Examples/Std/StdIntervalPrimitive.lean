/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth primitive with variable lower endpoint
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Examples.Std

/-- The oriented integral from `s` to `b` is smooth, has
derivative `-η`, obeys the evenness identity, and is strictly decreasing after division by a
positive constant on every interval where `η` is positive. -/
theorem intervalPrimitive {η : ℝ → ℝ} {b : ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hηc : HasCompactSupport η) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s => ∫ t in s..b, η t) ∧
      (∀ s : ℝ, HasDerivAt (fun s => ∫ t in s..b, η t) (-η s) s) ∧
        (0 < b → Function.Even η →
          (∫ t in (0 : ℝ)..b, η t) = (1 / 2 : ℝ) * (∫ t in (-b)..b, η t)) ∧
          (∀ J : Set ℝ, OrdConnected J → (∀ s ∈ J, 0 < η s) → ∀ M : ℝ, 0 < M →
            StrictAntiOn (fun s => (∫ t in s..b, η t) / M) J) := by
  let P : ℝ → ℝ := fun s => ∫ t in s..b, η t
  have hηcont : Continuous η := hη.continuous
  have hηint (a c : ℝ) : IntervalIntegrable η volume a c := hηcont.intervalIntegrable a c
  have hPderiv (s : ℝ) : HasDerivAt P (-η s) s := by
    simpa only [P] using intervalIntegral.integral_hasDerivAt_left
      (hηint s b) (hηcont.stronglyMeasurableAtFilter volume (𝓝 s)) (hηcont.continuousAt)
  have hPderiv_eq : deriv P = fun s => -η s := by
    funext s
    exact (hPderiv s).deriv
  have hPsmooth : ContDiff ℝ (⊤ : ℕ∞) P := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun s => (hPderiv s).differentiableAt, ?_⟩
    rw [hPderiv_eq]
    exact ContDiff.neg hη
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [P] using hPsmooth
  · intro s
    simpa only [P] using hPderiv s
  · intro hb heven
    have hleft : (∫ t in (-b)..(0 : ℝ), η t) = ∫ t in (0 : ℝ)..b, η t := by
      calc
        (∫ t in (-b)..(0 : ℝ), η t) = ∫ t in (-b)..(0 : ℝ), η (-t) := by
          apply intervalIntegral.integral_congr
          intro t ht
          exact (heven t).symm
        _ = ∫ t in (0 : ℝ)..b, η t := by
          simpa only [neg_zero, neg_neg] using
            (intervalIntegral.integral_comp_neg (f := η) (a := -b) (b := 0))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hηint (-b) 0) (hηint 0 b)
    calc
      (∫ t in (0 : ℝ)..b, η t) = (1 / 2 : ℝ) *
          ((∫ t in (-b)..(0 : ℝ), η t) + ∫ t in (0 : ℝ)..b, η t) := by
            rw [hleft]
            ring
      _ = (1 / 2 : ℝ) * (∫ t in (-b)..b, η t) := by rw [hadd]
  · intro J hJ hηpos M hM
    have hPcont : ContinuousOn P J := hPsmooth.continuous.continuousOn
    have hdivcont : ContinuousOn (fun s => P s / M) J := hPcont.div_const M
    have hdivderiv : ∀ s : ℝ, HasDerivAt (fun s => P s / M) (-η s / M) s := by
      intro s
      exact (hPderiv s).div_const M
    have hneg : ∀ s ∈ interior J, deriv (fun s => P s / M) s < 0 := by
      intro s hs
      rw [(hdivderiv s).deriv]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (hηpos s (interior_subset hs))) hM
    change StrictAntiOn (fun s => P s / M) J
    exact strictAntiOn_of_deriv_neg hJ.convex hdivcont hneg

end GKEK.Internal.Examples.Std
