/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPITrajectory
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.VelocityTerms
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.DriftAverage
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Integrated velocity-segment and drift bounds -/

@[expose] public section

open MeasureTheory
open ENNReal
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- The transport paths in the velocity and drift estimate remain in the smoothing region (the
velocity drift step in the proof of the kinetic Poincaré inequality with error). -/
theorem hpiVelocityDriftPathInU' {d : ℕ}
    (ε η : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η < 1)
    (fδ : ℝ × GKEK.Phase d → ℝ) (Gδ : ℝ × GKEK.Phase d → ℝ)
    (V : Set (ℝ × GKEK.Phase d)) (_hV : IsOpen V)
    (hfδ : ContDiffOn ℝ 1 fδ V) (hGδ : ContinuousOn Gδ V)
    (hU' : {w : ℝ × GKEK.Phase d |
      -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4} ⊆ V)
    (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) (hzη : z.1 ≤ -η)
    (z' : ℝ × GKEK.Phase d)
    (hz' : z' ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (z'.1 + τ * (z.1 - z'.1),
        GKEK.Phase.mk
          (z'.2.q + τ • ((z.2.q + ε • z'.2.p) - z'.2.q))
          ((z.1 - z'.1)⁻¹ • ((z.2.q + ε • z'.2.p) - z'.2.q))) ∈
        {w : ℝ × GKEK.Phase d |
          -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4} := by
  let U' : Set (ℝ × GKEK.Phase d) :=
    {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4}
  let X : GKEK.Pos d := z.2.q + ε • z'.2.p
  let W : GKEK.Pos d := (z.1 - z'.1)⁻¹ • (X - z'.2.q)
  have hfδ' : ContDiffOn ℝ 1 fδ U' := hfδ.mono hU'
  have hGδ' : ContinuousOn Gδ U' := hGδ.mono hU'
  obtain ⟨_, _, _, hpaths, _, _, _, _, _⟩ :=
    hpiTrajectoryVelocitySegments ε η hε hε1 hη hη1 fδ Gδ hfδ' hGδ' z hz hzη z' hz'
  intro τ hτ
  simpa [U', X, W] using (hpaths τ hτ).1

/-- The full velocity and drift integral bound (the velocity drift step in the proof of the kinetic
Poincaré inequality with error). -/
theorem hpiVelocityDriftBound {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε η : ℝ), (hε : 0 < ε) → ε ≤ 1 →
      (hη : 0 < η) → η < 1 →
      ∀ (fδ : ℝ × GKEK.Phase d → ℝ) (Gδ : ℝ × GKEK.Phase d → ℝ)
        (V : Set (ℝ × GKEK.Phase d)), IsOpen V → ContDiffOn ℝ 1 fδ V →
        ContinuousOn Gδ V →
        ∀ (ϕ : GKEK.Phase d → ℝ), ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
          (∀ w, 0 ≤ ϕ w ∧ ϕ w ≤ 1) →
          Function.support ϕ ⊆
            {w : GKEK.Phase d | ‖w.q‖ < 1 ∧ ‖w.p‖ < 1} →
          let Qone : Set (ℝ × GKEK.Phase d) :=
            GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)
          let Qpast : Set (ℝ × GKEK.Phase d) :=
            GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (-2, GKEK.Phase.mk 0 0)
          let U' : Set (ℝ × GKEK.Phase d) :=
            {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
          U' ⊆ V →
          IntegrableOn (fun z => ‖GKEK.gradP fδ z‖) U' volume →
          IntegrableOn (fun z => |Gδ z|) U' volume →
          let X : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d → GKEK.Pos d :=
            fun z z' => z.2.q + ε • z'.2.p
          let W : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d → GKEK.Pos d :=
            fun z z' => (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
          let J₂ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d → ℝ :=
            fun z z' => fδ (z.1, GKEK.Phase.mk (X z z') z.2.p) -
              fδ (z.1, GKEK.Phase.mk (X z z') (W z z'))
          let J₄ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d → ℝ :=
            fun z z' => fδ (z'.1, GKEK.Phase.mk z'.2.q (W z z')) - fδ z'
          (∀ z ∈ Qone ∩ {z | z.1 ≤ -η}, ∀ z' ∈ Qpast,
            ∀ τ ∈ Set.Icc (0 : ℝ) 1,
              (z'.1 + τ * (z.1 - z'.1),
                GKEK.Phase.mk (z'.2.q + τ • (X z z' - z'.2.q))
                  (W z z')) ∈ U') ∧
          ∫ z in Qone ∩ {z | z.1 ≤ -η},
            (∫ z' in Qpast,
              ((|J₂ z z'| + |J₄ z z'|) +
                3 * ∫ τ in Set.Icc (0 : ℝ) 1,
                  |Gδ (z'.1 + τ * (z.1 - z'.1),
                    GKEK.Phase.mk (z'.2.q + τ • (X z z' - z'.2.q))
                      (W z z'))| ∂volume) * ϕ z'.2 ∂volume) ∂volume ≤
            C * (∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume +
              ∫ z in U', |Gδ z| ∂volume) := by
  classical
  obtain ⟨Cvel, hCvel, hVelocity⟩ := hpi_velocity_terms_integrable_bound (d := d)
  obtain ⟨Cdrift, hCdrift, hDrift⟩ := hpi_drift_average_integrable_bound (d := d)
  let C : ℝ := Cvel + 3 * Cdrift + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε η hε hε1 hη hη1 fδ Gδ V hV hfδ hGδ ϕ hϕ hϕc hϕbounds hϕsupport
  dsimp only
  intro hUV hGradInt hGInt
  let Q : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)
  let U' : Set (ℝ × GKEK.Phase d) :=
    {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
  let X : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z z' => z.2.q + ε • z'.2.p
  let W : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z z' => (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
  let J₂ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d → ℝ :=
    fun z z' => fδ (z.1, GKEK.Phase.mk (X z z') z.2.p) -
      fδ (z.1, GKEK.Phase.mk (X z z') (W z z'))
  let J₄ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d → ℝ :=
    fun z z' => fδ (z'.1, GKEK.Phase.mk z'.2.q (W z z')) - fδ z'
  let μ : Measure ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) :=
    (volume.restrict Q).prod (volume.restrict Qpast)
  let A : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ :=
    fun a => |J₂ a.1 a.2| + |J₄ a.1 a.2|
  let D : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ :=
    fun a => ∫ τ in Set.Icc (0 : ℝ) 1,
      |Gδ (a.2.1 + τ * (a.1.1 - a.2.1),
        GKEK.Phase.mk (a.2.2.q + τ • (X a.1 a.2 - a.2.2.q))
          (W a.1 a.2))| ∂volume
  let P : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ :=
    fun a => A a + 3 * D a
  let F : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ :=
    fun a => P a * ϕ a.2.2
  have hfδU : ContDiffOn ℝ 1 fδ U' := hfδ.mono hUV
  have hGδU : ContinuousOn Gδ U' := hGδ.mono hUV
  have hPath : ∀ z ∈ Q, ∀ z' ∈ Qpast, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (z'.1 + τ * (z.1 - z'.1),
        GKEK.Phase.mk (z'.2.q + τ • (X z z' - z'.2.q)) (W z z')) ∈ U' := by
    intro z hz z' hz' τ hτ
    rcases hz with ⟨hz, hzη⟩
    simpa [Q, Qpast, U', X, W] using
      hpiVelocityDriftPathInU' ε η hε hε1 hη hη1 fδ Gδ V hV hfδ hGδ
        hUV z hz hzη z' hz' τ hτ
  have hVelocity' := hVelocity ε η hε hε1 hη hη1 fδ hfδU hGradInt
  have hDrift' := hDrift ε η hε hε1 hη hη1 Gδ hGδU hGInt
  have hAint : Integrable A μ := by
    simpa [A, μ, Q, Qpast, J₂, J₄, X, W] using hVelocity'.1
  have hAbound : (∫ a, A a ∂μ) ≤ Cvel * ∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume := by
    simpa [A, μ, Q, Qpast, U', J₂, J₄, X, W] using hVelocity'.2
  have hDint : Integrable D μ := by
    simpa [D, μ, Q, Qpast, U', X, W] using hDrift'.1
  have hDbound : (∫ a, D a ∂μ) ≤ Cdrift * ∫ z in U', |Gδ z| ∂volume := by
    simpa [D, μ, Q, Qpast, U', X, W] using hDrift'.2
  have hDnonneg : ∀ a, 0 ≤ D a := by
    intro a
    exact setIntegral_nonneg measurableSet_Icc fun τ _ => abs_nonneg _
  have hPnonneg : ∀ a, 0 ≤ P a := by
    intro a
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (by norm_num) (hDnonneg a))
  have hDscaled : Integrable (fun a => 3 * D a) μ := by
    simpa [smul_eq_mul] using hDint.const_mul 3
  have hPint : Integrable P μ := by
    have hPfun : P = A + (fun a => 3 * D a) := by
      funext a
      rfl
    rw [hPfun]
    exact hAint.add hDscaled
  have hϕmeas : AEStronglyMeasurable (fun a => ϕ a.2.2) μ := by
    exact (hϕ.continuous.measurable.comp
      (measurable_snd.comp measurable_snd)).aestronglyMeasurable
  have hϕbound : ∀ᵐ a ∂μ, ‖ϕ a.2.2‖ ≤ 1 := by
    filter_upwards with a
    have h := hϕbounds a.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hFint : Integrable F μ := by
    simpa [F, P] using hPint.mul_bdd (c := 1) hϕmeas hϕbound
  have hFleP : F ≤ᵐ[μ] P := by
    filter_upwards with a
    dsimp [F]
    calc
      P a * ϕ a.2.2 ≤ P a * 1 :=
        mul_le_mul_of_nonneg_left (hϕbounds a.2.2).2 (hPnonneg a)
      _ = P a := by ring
  have hPtotal : (∫ a, P a ∂μ) =
      (∫ a, A a ∂μ) + 3 * (∫ a, D a ∂μ) := by
    calc
      ∫ a, P a ∂μ = ∫ a, (A a + 3 * D a) ∂μ := by rfl
      _ = (∫ a, A a ∂μ) + ∫ a, 3 * D a ∂μ := integral_add hAint hDscaled
      _ = (∫ a, A a ∂μ) + 3 * (∫ a, D a ∂μ) := by rw [integral_const_mul]
  have hgrad0 : 0 ≤ ∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  have hG0 : 0 ≤ ∫ z in U', |Gδ z| ∂volume :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have hcoefVel : Cvel ≤ C := by dsimp [C]; linarith
  have hcoefDrift : 3 * Cdrift ≤ C := by dsimp [C]; linarith
  have hnumeric : Cvel * (∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume) +
      3 * (Cdrift * (∫ z in U', |Gδ z| ∂volume)) ≤
      C * ((∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume) +
        ∫ z in U', |Gδ z| ∂volume) := by
    calc
      _ ≤ C * (∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume) +
          C * (∫ z in U', |Gδ z| ∂volume) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right hcoefVel hgrad0
            · calc
                3 * (Cdrift * (∫ z in U', |Gδ z| ∂volume)) =
                    (3 * Cdrift) * (∫ z in U', |Gδ z| ∂volume) := by ring
                _ ≤ C * (∫ z in U', |Gδ z| ∂volume) :=
                  mul_le_mul_of_nonneg_right hcoefDrift hG0
      _ = _ := by ring
  have hmainbound : (∫ a, F a ∂μ) ≤
      C * ((∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume) +
        ∫ z in U', |Gδ z| ∂volume) := by
    calc
      ∫ a, F a ∂μ ≤ ∫ a, P a ∂μ := integral_mono_ae hFint hPint hFleP
      _ = (∫ a, A a ∂μ) + 3 * (∫ a, D a ∂μ) := hPtotal
      _ ≤ Cvel * (∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume) +
          3 * (Cdrift * (∫ z in U', |Gδ z| ∂volume)) := by
            exact add_le_add hAbound
              (mul_le_mul_of_nonneg_left hDbound (by norm_num))
      _ ≤ C * ((∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume) +
          ∫ z in U', |Gδ z| ∂volume) := hnumeric
  have hiter :
      (∫ z in Q, (∫ z' in Qpast,
        (A (z, z') + 3 * D (z, z')) * ϕ z'.2 ∂volume) ∂volume) =
      ∫ a, F a ∂μ := by
    simpa [F, P, μ] using (integral_prod F hFint).symm
  constructor
  · simpa [Q, Qpast, U', X, W] using hPath
  · rw [hiter]
    exact hmainbound

end GKEK.Internal.Regularity
