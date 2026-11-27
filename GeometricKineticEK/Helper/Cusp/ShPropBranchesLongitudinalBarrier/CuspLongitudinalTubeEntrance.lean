/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Thermal entrance into the longitudinal tube

The longitudinal barrier step in the proof of Proposition (sh:prop:branches). -/

@[expose] public section

open Filter Set

namespace GKEK.Internal.Cusp

/-- Proves the longitudinal barrier step in the proof of Proposition (sh:prop:branches): every
transverse point below a strict thermal cutoff enters the closure of the positive longitudinal tube
at the initial thermal momentum. -/
theorem cuspLongitudinalTubeEntrance {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin (d - 1)))}
    {Q : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {f k Ebar : ℝ → ℝ} {ε θ K δ P : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ) (hK : 0 ≤ K) (hδ : 0 < δ) (hP : 0 < P)
    (hf0 : f 0 = 0) (hE0 : Ebar 0 = ε * P ^ 2 / 2)
    (hfcont : ContinuousAt f 0) (hEcont : ContinuousAt Ebar 0)
    (hk : ∀ t ∈ Ioo 0 δ, 0 ≤ k t) {T : ℝ} (hTK : T < K)
    {y v : EuclideanSpace ℝ (Fin (d - 1))} (hy : y ∈ Y)
    (hQ : Q y v ≤ T * ε) :
    cuspChartPoint (d := d) 0 y (Real.sqrt ε * P) v ∈
      closure (cuspTube (d := d) Y Q f k Ebar ε θ K δ) := by
  let p₀ : ℝ := Real.sqrt ε * P
  let F : ℝ → Chart (d - 1) × Chart (d - 1) := fun t => cuspChartPoint t y p₀ v
  have hp₀ : 0 < p₀ := by
    dsimp [p₀]
    exact mul_pos (Real.sqrt_pos.2 hε) hP
  have hp₀sq : p₀ ^ 2 / 2 = ε * P ^ 2 / 2 := by
    dsimp [p₀]
    rw [mul_pow, Real.sq_sqrt hε.le]
  have hFcont : Continuous F := by
    dsimp [F, cuspChartPoint]
    fun_prop
  have hFlimit : Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds (F 0)) :=
    hFcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzeroEnergy : p₀ ^ 2 / 2 - f 0 - Ebar 0 = 0 := by
    rw [hf0, hE0, hp₀sq]
    ring
  have hwidthAtZero :
      |p₀ ^ 2 / 2 - f 0 - Ebar 0| - θ * (ε + f 0) < 0 := by
    rw [hzeroEnergy, abs_zero, hf0]
    nlinarith [mul_pos hθ hε]
  have hwidthCont : ContinuousAt
      (fun t => |p₀ ^ 2 / 2 - f t - Ebar t| - θ * (ε + f t)) 0 := by
    fun_prop
  have hwidthEvent : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      |p₀ ^ 2 / 2 - f t - Ebar t| < θ * (ε + f t) := by
    have hevent := hwidthCont.eventually_lt continuousAt_const hwidthAtZero
    filter_upwards [hevent.filter_mono nhdsWithin_le_nhds] with t ht
    exact sub_neg.mp ht
  have htδNhds : ∀ᶠ t in nhds 0, t < δ := Iio_mem_nhds hδ
  have htδevent : ∀ᶠ t in nhdsWithin 0 (Ioi 0), t < δ :=
    htδNhds.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ t in nhdsWithin 0 (Ioi 0), F t ∈
      cuspTube (d := d) Y Q f k Ebar ε θ K δ := by
    filter_upwards [self_mem_nhdsWithin, htδevent, hwidthEvent]
      with t htpos htδ hwidth
    have hQsmall : Q y v < K * (ε + k t) := by
      have hTε : T * ε < K * ε := mul_lt_mul_of_pos_right hTK hε
      have hkpos : 0 ≤ k t := hk t ⟨htpos, htδ⟩
      calc
        Q y v ≤ T * ε := hQ
        _ < K * ε := hTε
        _ ≤ K * (ε + k t) := by
          nlinarith [mul_nonneg hK hkpos]
    change 0 < t ∧ t < δ ∧ 0 < p₀ ∧
      |p₀ ^ 2 / 2 - f t - Ebar t| < θ * (ε + f t) ∧
      y ∈ Y ∧ Q y v < K * (ε + k t)
    exact ⟨htpos, htδ, hp₀, hwidth, hy, hQsmall⟩
  have hlimMem : F 0 ∈ closure (cuspTube (d := d) Y Q f k Ebar ε θ K δ) :=
    mem_closure_of_tendsto hFlimit hmem
  simpa [F, p₀] using hlimMem

end GKEK.Internal.Cusp
