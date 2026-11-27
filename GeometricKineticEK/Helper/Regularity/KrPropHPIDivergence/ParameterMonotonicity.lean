/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Parameter integration for the kinetic Poincaré inequality

The divergence step in the proof of the kinetic Poincaré inequality with error. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem hpiContinuousRestrictedIntegral
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
    [OpensMeasurableSpace Y] [SecondCountableTopologyEither Y ℝ]
    {μ : Measure Y} [IsLocallyFiniteMeasure μ]
    {D K : Set Y} (hDK : D ⊆ K) (hK : IsCompact K)
    (f : X → Y → ℝ) (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ y in D, f x y ∂μ) := by
  let μD : Measure Y := μ.restrict D
  have hμ : μD.restrict K = μ.restrict D := by
    dsimp [μD]
    rw [Measure.restrict_restrict hK.measurableSet, inter_eq_right.mpr hDK]
  have hcont := continuous_parametric_integral_of_continuous
    (μ := μD) hf hK
  rw [hμ] at hcont
  exact hcont

/-- The integral in the momentum variable is bounded by the parameter mixture integral. The
divergence step in the proof of the kinetic Poincaré inequality with error. -/
theorem hpi_integral_parameters_le_time_mix {d : ℕ} (η : ℝ)
    (A : ℝ × (ℝ × (ℝ × GKEK.Pos d)) → ℝ) (hA : Continuous A)
    (H : ℝ → ℝ) (hH : Continuous H)
    (hle : ∀ t ∈ Set.Ioc (-1 : ℝ) (-η), ∀ s ∈ Set.Ioc (-3 : ℝ) (-2),
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball 0 1,
        A (t, (s, (τ, x))) ≤ H (τ * t + (1 - τ) * s)) :
    (∫ t in Set.Ioc (-1 : ℝ) (-η),
      ∫ s in Set.Ioc (-3 : ℝ) (-2),
        ∫ τ in Set.Icc (0 : ℝ) 1,
          ∫ x in Metric.ball (0 : GKEK.Pos d) 1, A (t, (s, (τ, x))) ∂volume
            ∂volume ∂volume ∂volume) ≤
      ((volume : Measure (GKEK.Pos d)) (Metric.ball 0 1)).toReal *
        ∫ t in Set.Ioc (-1 : ℝ) (-η),
          ∫ s in Set.Ioc (-3 : ℝ) (-2),
            ∫ τ in Set.Icc (0 : ℝ) 1, H (τ * t + (1 - τ) * s) ∂volume ∂volume ∂volume := by
  have hballVol : (volume : Measure (GKEK.Pos d)) (Metric.ball 0 1) < ∞ := by
    have hclosed : (volume : Measure (GKEK.Pos d))
        (Metric.closedBall (0 : GKEK.Pos d) 1) < ∞ :=
      (isCompact_closedBall (0 : GKEK.Pos d) 1).measure_lt_top
    exact lt_of_le_of_lt (measure_mono (Metric.ball_subset_closedBall :
      Metric.ball (0 : GKEK.Pos d) 1 ⊆ Metric.closedBall 0 1)) hclosed
  let C : ℝ := ((volume : Measure (GKEK.Pos d)) (Metric.ball 0 1)).toReal
  let F₃ : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    ∫ x in Metric.ball (0 : GKEK.Pos d) 1, A (p.1, (p.2.1, (p.2.2, x))) ∂volume
  let F₂ : ℝ × ℝ → ℝ := fun p => ∫ τ in Set.Icc (0 : ℝ) 1,
    F₃ (p.1, (p.2, τ)) ∂volume
  let G₂ : ℝ × ℝ → ℝ := fun p => ∫ τ in Set.Icc (0 : ℝ) 1,
    C * H (τ * p.1 + (1 - τ) * p.2) ∂volume
  let F₁ : ℝ → ℝ := fun t => ∫ s in Set.Ioc (-3 : ℝ) (-2), F₂ (t, s) ∂volume
  let G₁ : ℝ → ℝ := fun t => ∫ s in Set.Ioc (-3 : ℝ) (-2), G₂ (t, s) ∂volume
  have hF₃ : Continuous F₃ := by
    dsimp [F₃]
    apply hpiContinuousRestrictedIntegral (μ := volume)
      (D := Metric.ball (0 : GKEK.Pos d) 1)
      (K := Metric.closedBall (0 : GKEK.Pos d) 1)
      (Metric.ball_subset_closedBall :
        Metric.ball (0 : GKEK.Pos d) 1 ⊆ Metric.closedBall 0 1)
      (isCompact_closedBall (0 : GKEK.Pos d) 1)
    exact hA.comp (by fun_prop)
  have hF₂ : Continuous F₂ := by
    dsimp [F₂]
    apply hpiContinuousRestrictedIntegral (μ := volume)
      (D := Set.Icc (0 : ℝ) 1) (K := Set.Icc (0 : ℝ) 1)
      (Subset.rfl) isCompact_Icc
    exact hF₃.comp (by fun_prop)
  have hG₂ : Continuous G₂ := by
    dsimp [G₂]
    apply hpiContinuousRestrictedIntegral (μ := volume)
      (D := Set.Icc (0 : ℝ) 1) (K := Set.Icc (0 : ℝ) 1)
      (Subset.rfl) isCompact_Icc
    exact (continuous_const.mul (hH.comp (by fun_prop)))
  have hF₁ : Continuous F₁ := by
    dsimp [F₁]
    apply hpiContinuousRestrictedIntegral (μ := volume)
      (D := Set.Ioc (-3 : ℝ) (-2)) (K := Set.Icc (-3 : ℝ) (-2))
      Ioc_subset_Icc_self isCompact_Icc
    exact hF₂
  have hG₁ : Continuous G₁ := by
    dsimp [G₁]
    apply hpiContinuousRestrictedIntegral (μ := volume)
      (D := Set.Ioc (-3 : ℝ) (-2)) (K := Set.Icc (-3 : ℝ) (-2))
      Ioc_subset_Icc_self isCompact_Icc
    exact hG₂
  have hball (t : ℝ) (ht : t ∈ Set.Ioc (-1 : ℝ) (-η))
      (s : ℝ) (hs : s ∈ Set.Ioc (-3 : ℝ) (-2))
      (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      F₃ (t, (s, τ)) ≤ C * H (τ * t + (1 - τ) * s) := by
    have hcontA : Continuous (fun x : GKEK.Pos d => A (t, (s, (τ, x)))) :=
      hA.comp (by fun_prop)
    have hcontC : Continuous (fun _ : GKEK.Pos d => H (τ * t + (1 - τ) * s)) :=
      continuous_const
    have hAint : IntegrableOn (fun x : GKEK.Pos d => A (t, (s, (τ, x))))
        (Metric.ball 0 1) volume :=
      (hcontA.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : GKEK.Pos d) 1)).mono_set
        (Metric.ball_subset_closedBall :
          Metric.ball (0 : GKEK.Pos d) 1 ⊆ Metric.closedBall 0 1)
    have hHint : IntegrableOn (fun _ : GKEK.Pos d => H (τ * t + (1 - τ) * s))
        (Metric.ball 0 1) volume :=
      (hcontC.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : GKEK.Pos d) 1)).mono_set
        (Metric.ball_subset_closedBall :
          Metric.ball (0 : GKEK.Pos d) 1 ⊆ Metric.closedBall 0 1)
    have hmono := setIntegral_mono_on hAint hHint Metric.isOpen_ball.measurableSet
      (fun x hx => hle t ht s hs τ hτ x hx)
    change (∫ x in Metric.ball (0 : GKEK.Pos d) 1,
      A (t, (s, (τ, x))) ∂volume) ≤ C * H (τ * t + (1 - τ) * s)
    calc
      _ ≤ ∫ x in Metric.ball (0 : GKEK.Pos d) 1,
          H (τ * t + (1 - τ) * s) ∂volume := hmono
      _ = C * H (τ * t + (1 - τ) * s) := by
        rw [setIntegral_const, smul_eq_mul]
        rfl
  have hmix (t : ℝ) (ht : t ∈ Set.Ioc (-1 : ℝ) (-η))
      (s : ℝ) (hs : s ∈ Set.Ioc (-3 : ℝ) (-2)) :
      F₂ (t, s) ≤ G₂ (t, s) := by
    have hF₃τ : Continuous (fun τ : ℝ => F₃ (t, (s, τ))) :=
      hF₃.comp (by fun_prop)
    have hG₃τ : Continuous (fun τ : ℝ => C * H (τ * t + (1 - τ) * s)) :=
      continuous_const.mul (hH.comp (by fun_prop))
    have hmono := setIntegral_mono_on
      (hF₃τ.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ)) isCompact_Icc)
      (hG₃τ.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ)) isCompact_Icc)
      isCompact_Icc.measurableSet
      (fun τ hτ => hball t ht s hs τ hτ)
    exact hmono
  have htime (t : ℝ) (ht : t ∈ Set.Ioc (-1 : ℝ) (-η)) :
      F₁ t ≤ G₁ t := by
    have hF₂s : Continuous (fun s => F₂ (t, s)) := hF₂.comp (by fun_prop)
    have hG₂s : Continuous (fun s => G₂ (t, s)) := hG₂.comp (by fun_prop)
    exact setIntegral_mono_on
      ((hF₂s.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ)) isCompact_Icc).mono_set
        Ioc_subset_Icc_self)
      ((hG₂s.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ)) isCompact_Icc).mono_set
        Ioc_subset_Icc_self)
      measurableSet_Ioc
      (fun s hs => hmix t ht s hs)
  have houter := setIntegral_mono_on
    ((hF₁.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ)) isCompact_Icc).mono_set
      Ioc_subset_Icc_self)
    ((hG₁.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ)) isCompact_Icc).mono_set
      Ioc_subset_Icc_self)
    measurableSet_Ioc
    htime
  change (∫ t in Set.Ioc (-1 : ℝ) (-η), F₁ t ∂volume) ≤
    C * ∫ t in Set.Ioc (-1 : ℝ) (-η),
      ∫ s in Set.Ioc (-3 : ℝ) (-2),
        ∫ τ in Set.Icc (0 : ℝ) 1, H (τ * t + (1 - τ) * s) ∂volume ∂volume ∂volume
  calc
    _ ≤ ∫ t in Set.Ioc (-1 : ℝ) (-η), G₁ t ∂volume := houter
    _ = C * ∫ t in Set.Ioc (-1 : ℝ) (-η),
        ∫ s in Set.Ioc (-3 : ℝ) (-2),
          ∫ τ in Set.Icc (0 : ℝ) 1, H (τ * t + (1 - τ) * s) ∂volume ∂volume ∂volume := by
      simp [G₁, G₂, C, integral_const_mul]
end GKEK.Internal.Regularity

end
