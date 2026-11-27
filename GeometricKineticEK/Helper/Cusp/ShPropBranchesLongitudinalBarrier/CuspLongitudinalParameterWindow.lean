/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShLemProfileLossScale

/-!
# Longitudinal barrier parameter window

The small parameter window used in the longitudinal barrier construction.
-/

@[expose] public section

open Filter Set Topology

namespace GKEK.Internal.Cusp

/-- The longitudinal barrier step in the proof of Proposition (sh:prop:branches): choose a uniform
small longitudinal interval and, for each positive endpoint in it, an admissible noise window. -/
theorem cuspLongitudinalParameterWindow {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl)
    (hfconv : ConvexOn ℝ Set.univ f) (hfnonneg : ∀ t, 0 ≤ f t)
    (hfzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop)
    (γ thetaStar c₀ rstar δ₀ r K : ℝ)
    (hγ : 0 < γ) (hthetaStar : 0 < thetaStar) (hc₀ : 0 < c₀)
    (hrstar : 0 < rstar) (hδ₀ : 0 < δ₀) (hr : 0 < r) (hK : 0 < K) :
    ∃ δK, 0 < δK ∧ δK ≤ min δ₀ control.a₁ ∧ δK ≤ r ∧
      ∀ δ ∈ Ioo 0 δK,
        let θ := thetaStar * γ * cuspProfileAction f δ / f δ
        0 < θ ∧ θ ≤ c₀ / 4 ∧
          ∃ εδ, 0 < εδ ∧ εδ ≤ f δ ∧
            ∀ ε ∈ Ioo 0 εδ, K * (ε + control.k δ) < 7 * rstar / 16 := by
  have hprofile := profileLossScale f hfconv hfnonneg hfzero hsharp
  have hDsquare := hprofile.1
  have hDoverf := hprofile.2
  have hthetaTendsto :
      Tendsto (fun δ : ℝ => thetaStar * γ * cuspProfileAction f δ / f δ)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [div_eq_mul_inv, mul_assoc] using hDoverf.const_mul (thetaStar * γ)
  have hthetaEvent : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
      thetaStar * γ * cuspProfileAction f δ / f δ < c₀ / 4 :=
    hthetaTendsto.eventually (Iio_mem_nhds (by linarith))
  have hsharpEvent : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
      1 < f δ / δ ^ 2 := hsharp.eventually_gt_atTop 1
  have hDsquareEvent : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
      1 < cuspProfileAction f δ / δ ^ 2 := hDsquare.eventually_gt_atTop 1
  have hkContinuousOn : ContinuousOn control.k (Ico 0 control.a₁) :=
    control.k_locally_lipschitz.continuousOn
  have hkzero : (0 : ℝ) ∈ Ico 0 control.a₁ := ⟨le_rfl, control.a₁_pos⟩
  have hkAt : ContinuousWithinAt control.k (Ico 0 control.a₁) 0 :=
    hkContinuousOn.continuousWithinAt hkzero
  have hkTendsto : Tendsto control.k (nhdsWithin 0 (Ico 0 control.a₁)) (nhds 0) := by
    simpa only [ContinuousWithinAt, control.k_zero] using hkAt
  let κ : ℝ := 7 * rstar / (32 * K)
  have hκ : 0 < κ := by
    dsimp [κ]
    positivity
  have hkEvent : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ico 0 control.a₁), control.k δ < κ :=
    hkTendsto.eventually (Iio_mem_nhds hκ)
  have hthetaEventNhds : ∀ᶠ δ : ℝ in nhds 0,
      δ ∈ Ioi 0 → thetaStar * γ * cuspProfileAction f δ / f δ < c₀ / 4 :=
    eventually_nhdsWithin_iff.mp hthetaEvent
  have hsharpEventNhds : ∀ᶠ δ : ℝ in nhds 0,
      δ ∈ Ioi 0 → 1 < f δ / δ ^ 2 :=
    eventually_nhdsWithin_iff.mp hsharpEvent
  have hDsquareEventNhds : ∀ᶠ δ : ℝ in nhds 0,
      δ ∈ Ioi 0 → 1 < cuspProfileAction f δ / δ ^ 2 :=
    eventually_nhdsWithin_iff.mp hDsquareEvent
  have hkEventNhds : ∀ᶠ δ : ℝ in nhds 0,
      δ ∈ Ico 0 control.a₁ → control.k δ < κ :=
    eventually_nhdsWithin_iff.mp hkEvent
  have hEventNhds : ∀ᶠ δ : ℝ in nhds 0,
      (δ ∈ Ioi 0 →
        1 < f δ / δ ^ 2 ∧
        1 < cuspProfileAction f δ / δ ^ 2 ∧
        thetaStar * γ * cuspProfileAction f δ / f δ < c₀ / 4) ∧
        (δ ∈ Ico 0 control.a₁ → control.k δ < κ) := by
    filter_upwards [hsharpEventNhds, hDsquareEventNhds, hthetaEventNhds, hkEventNhds]
      with δ hsharpδ hDδ hθδ hkδ
    exact ⟨fun hδ => ⟨hsharpδ hδ, hDδ hδ, hθδ hδ⟩, hkδ⟩
  obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.mp hEventNhds
  let δK : ℝ := min (min δ₀ control.a₁) (min r ρ)
  have hδK : 0 < δK := by
    dsimp [δK]
    exact lt_min (lt_min hδ₀ control.a₁_pos) (lt_min hr hρ)
  have hδKbound : δK ≤ min δ₀ control.a₁ := by
    dsimp [δK]
    exact min_le_left _ _
  have hδKr : δK ≤ r := by
    dsimp [δK]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδKρ : δK ≤ ρ := by
    dsimp [δK]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δK, hδK, hδKbound, hδKr, ?_⟩
  intro δ hδ
  have hδrho : δ < ρ := lt_of_lt_of_le hδ.2 hδKρ
  have hdist : dist δ 0 < ρ := by
    simpa [Real.dist_eq, abs_of_pos hδ.1] using hδrho
  have hδco : δ ∈ Ico 0 control.a₁ := by
    refine ⟨hδ.1.le, ?_⟩
    exact lt_of_lt_of_le hδ.2 (le_trans hδKbound (min_le_right δ₀ control.a₁))
  rcases hnear hdist with ⟨hprofileδ, hkδ⟩
  have ⟨hfsharpδ, hDscaleδ, hθsmall⟩ := hprofileδ hδ.1
  have hkSmall := hkδ hδco
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ.1
  have hfpos : 0 < f δ := by
    have hδsqf : δ ^ 2 < f δ := by
      simpa using (lt_div_iff₀ hδsq).mp hfsharpδ
    linarith
  have hDpos : 0 < cuspProfileAction f δ := by
    have hδsqD : δ ^ 2 < cuspProfileAction f δ := by
      simpa using (lt_div_iff₀ hδsq).mp hDscaleδ
    linarith
  have hθpos : 0 < thetaStar * γ * cuspProfileAction f δ / f δ := by
    exact div_pos (mul_pos (mul_pos hthetaStar hγ) hDpos) hfpos
  have hεcap : 0 < 7 * rstar / (32 * K) := by positivity
  let εδ : ℝ := min (f δ) (7 * rstar / (32 * K))
  have hεpos : 0 < εδ := by
    dsimp [εδ]
    exact lt_min hfpos hεcap
  have hεf : εδ ≤ f δ := by
    dsimp [εδ]
    exact min_le_left _ _
  refine ⟨hθpos, le_of_lt hθsmall, εδ, hεpos, hεf, ?_⟩
  intro ε hε
  have hεcap' : ε < 7 * rstar / (32 * K) :=
    lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hεK : K * ε < 7 * rstar / 32 := by
    calc
      K * ε < K * (7 * rstar / (32 * K)) := mul_lt_mul_of_pos_left hεcap' hK
      _ = 7 * rstar / 32 := by field_simp
  have hkK : K * control.k δ < 7 * rstar / 32 := by
    calc
      K * control.k δ < K * κ := mul_lt_mul_of_pos_left hkSmall hK
      _ = 7 * rstar / 32 := by dsimp [κ]; field_simp
  calc
    K * (ε + control.k δ) = K * ε + K * control.k δ := by ring
    _ < 7 * rstar / 32 + 7 * rstar / 32 := add_lt_add hεK hkK
    _ = 7 * rstar / 16 := by ring

end GKEK.Internal.Cusp
