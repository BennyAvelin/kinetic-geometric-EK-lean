/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPITrajectory
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.GradientContinuity
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.J2Path
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.J4Path
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.PathAverage

/-! # Integrability of the two velocity terms -/

@[expose] public section

open MeasureTheory ENNReal

namespace GKEK.Internal.Regularity

noncomputable section

private abbrev hpiVelocitySpace (d : ℕ) := ℝ × GKEK.Phase d

private def hpiVelocityJ2Path {d : ℕ} (ε : ℝ)
    (a : hpiVelocitySpace d × hpiVelocitySpace d) (τ : ℝ) : hpiVelocitySpace d :=
  let z := a.1
  let z' := a.2
  let X := z.2.q + ε • z'.2.p
  let W := (z.1 - z'.1)⁻¹ • (X - z'.2.q)
  (z.1, GKEK.Phase.mk X (τ • z.2.p + (1 - τ) • W))

private def hpiVelocityJ4Path {d : ℕ} (ε : ℝ)
    (a : hpiVelocitySpace d × hpiVelocitySpace d) (τ : ℝ) : hpiVelocitySpace d :=
  let z := a.1
  let z' := a.2
  let X := z.2.q + ε • z'.2.p
  let W := (z.1 - z'.1)⁻¹ • (X - z'.2.q)
  (z'.1, GKEK.Phase.mk z'.2.q (τ • W + (1 - τ) • z'.2.p))

private theorem hpiVelocityPhaseMkMeasurable {d : ℕ} :
    Measurable (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) := by
  let e : GKEK.Phase d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toHomeomorph.toMeasurableEquiv
  have heq : (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) = e.symm := by
    funext z
    rfl
  rw [heq]
  exact e.symm.measurable

private theorem hpiVelocityPhaseQContinuous {d : ℕ} :
    Continuous (fun z : GKEK.Phase d => z.q) := by
  change Continuous (fun z : GKEK.Phase d => WithLp.fst (p := 2) z)
  exact WithLp.continuous_fst (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)

private theorem hpiVelocityPhasePContinuous {d : ℕ} :
    Continuous (fun z : GKEK.Phase d => z.p) := by
  change Continuous (fun z : GKEK.Phase d => WithLp.snd (p := 2) z)
  exact WithLp.continuous_snd (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)

private theorem hpiVelocityPhaseQMeasurable {d : ℕ} :
    Measurable (fun z : GKEK.Phase d => z.q) := hpiVelocityPhaseQContinuous.measurable

private theorem hpiVelocityPhasePMeasurable {d : ℕ} :
    Measurable (fun z : GKEK.Phase d => z.p) := hpiVelocityPhasePContinuous.measurable

private theorem hpiVelocityPhaseCoordsMeasurable {d : ℕ} :
    Measurable (fun z : GKEK.Phase d => (z.q, z.p)) := by
  let e : GKEK.Phase d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toHomeomorph.toMeasurableEquiv
  have heq : (fun z : GKEK.Phase d => (z.q, z.p)) = e := by
    funext z
    rfl
  rw [heq]
  exact e.measurable

private theorem hpiVelocityJ2PathMeasurable {d : ℕ} (ε : ℝ) :
    Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      hpiVelocityJ2Path ε a.1 a.2) := by
  dsimp [hpiVelocityJ2Path]
  have hphaseZ : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ => a.1.1.2) := by
    exact measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hphaseZ' : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ => a.1.2.2) := by
    exact measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hcoordsZ := hpiVelocityPhaseCoordsMeasurable.comp hphaseZ
  have hcoordsZ' := hpiVelocityPhaseCoordsMeasurable.comp hphaseZ'
  have hqZ := measurable_fst.comp hcoordsZ
  have hpZ := measurable_snd.comp hcoordsZ
  have hqZ' := measurable_fst.comp hcoordsZ'
  have hpZ' := measurable_snd.comp hcoordsZ'
  have hgap : Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      a.1.1.1 - a.1.2.1) := by fun_prop
  have hX : Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      a.1.1.2.q + ε • a.1.2.2.p) := hqZ.add (hpZ'.const_smul ε)
  have hW : Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      (a.1.1.1 - a.1.2.1)⁻¹ •
        (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q)) :=
    hgap.inv.smul (hX.sub hqZ')
  have hV : Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      a.2 • a.1.1.2.p + (1 - a.2) •
        ((a.1.1.1 - a.1.2.1)⁻¹ •
          (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q))) := by
    exact (measurable_snd.smul hpZ).add
      ((measurable_const.sub measurable_snd).smul hW)
  have hcoords : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      (a.1.1.2.q + ε • a.1.2.2.p,
        a.2 • a.1.1.2.p + (1 - a.2) •
          ((a.1.1.1 - a.1.2.1)⁻¹ •
            (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q)))) :=
    hX.prodMk hV
  have hphase : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      GKEK.Phase.mk (a.1.1.2.q + ε • a.1.2.2.p)
        (a.2 • a.1.1.2.p + (1 - a.2) •
          ((a.1.1.1 - a.1.2.1)⁻¹ •
            (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q)))) := by
    exact hpiVelocityPhaseMkMeasurable.comp hcoords
  have htime : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ => a.1.1.1) := by
    fun_prop
  exact htime.prodMk hphase

private theorem hpiVelocityJ4PathMeasurable {d : ℕ} (ε : ℝ) :
    Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      hpiVelocityJ4Path ε a.1 a.2) := by
  dsimp [hpiVelocityJ4Path]
  have hphaseZ : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ => a.1.1.2) := by
    exact measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hphaseZ' : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ => a.1.2.2) := by
    exact measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hcoordsZ := hpiVelocityPhaseCoordsMeasurable.comp hphaseZ
  have hcoordsZ' := hpiVelocityPhaseCoordsMeasurable.comp hphaseZ'
  have hqZ := measurable_fst.comp hcoordsZ
  have hpZ' := measurable_snd.comp hcoordsZ'
  have hqZ' := measurable_fst.comp hcoordsZ'
  have hgap : Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      a.1.1.1 - a.1.2.1) := by fun_prop
  have hX : Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      a.1.1.2.q + ε • a.1.2.2.p) := hqZ.add (hpZ'.const_smul ε)
  have hW : Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      (a.1.1.1 - a.1.2.1)⁻¹ •
        (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q)) :=
    hgap.inv.smul (hX.sub hqZ')
  have hV : Measurable (fun a : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      a.2 • ((a.1.1.1 - a.1.2.1)⁻¹ •
          (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q)) +
        (1 - a.2) • a.1.2.2.p) := by
    exact (measurable_snd.smul hW).add
      ((measurable_const.sub measurable_snd).smul hpZ')
  have hcoords : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      (a.1.2.2.q, a.2 • ((a.1.1.1 - a.1.2.1)⁻¹ •
          (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q)) +
        (1 - a.2) • a.1.2.2.p)) := hqZ'.prodMk hV
  have hphase : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ =>
      GKEK.Phase.mk (a.1.2.2.q)
        (a.2 • ((a.1.1.1 - a.1.2.1)⁻¹ •
          (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q)) +
        (1 - a.2) • a.1.2.2.p)) := by
    exact hpiVelocityPhaseMkMeasurable.comp hcoords
  have htime : Measurable (fun a :
      (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ => a.1.2.1) := by
    fun_prop
  exact htime.prodMk hphase

private theorem hpiVelocityBoxOpen {d : ℕ} (η : ℝ) :
    IsOpen {z : hpiVelocitySpace d |
      -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4} := by
  have hq : Continuous (fun z : hpiVelocitySpace d => ‖z.2.q‖) :=
    continuous_norm.comp (hpiVelocityPhaseQContinuous.comp continuous_snd)
  have hp : Continuous (fun z : hpiVelocitySpace d => ‖z.2.p‖) :=
    continuous_norm.comp (hpiVelocityPhasePContinuous.comp continuous_snd)
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))

private theorem hpiVelocityCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : hpiVelocitySpace d) :
    MeasurableSet (GKEK.kineticCylinder (d := d) r hr z₀) := by
  have hcoords : Measurable (fun z : hpiVelocitySpace d => (z.2.q, z.2.p)) :=
    hpiVelocityPhaseCoordsMeasurable.comp measurable_snd
  have hq : Measurable (fun z : hpiVelocitySpace d => z.2.q) :=
    measurable_fst.comp hcoords
  have hp : Measurable (fun z : hpiVelocitySpace d => z.2.p) :=
    measurable_snd.comp hcoords
  have htime : Measurable (fun z : hpiVelocitySpace d => z.1 - z₀.1) :=
    measurable_fst.sub measurable_const
  have hq' : Measurable (fun z : hpiVelocitySpace d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) :=
    (hq.sub measurable_const).sub (htime.smul_const z₀.2.p)
  have hp' : Measurable (fun z : hpiVelocitySpace d => z.2.p - z₀.2.p) :=
    hp.sub measurable_const
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (measurable_norm.comp hq') measurable_const).inter
        (measurableSet_lt (measurable_norm.comp hp') measurable_const)))

/-- The velocity drift step in the proof of the kinetic Poincaré inequality with error. The two
velocity-segment terms are integrable on the present/past product cylinder, with a uniform bound by
the local momentum-gradient integral. -/
theorem hpi_velocity_terms_integrable_bound {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε η : ℝ), 0 < ε → ε ≤ 1 → 0 < η → η < 1 →
      ∀ (fδ : ℝ × GKEK.Phase d → ℝ),
        let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∩
          {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
        let Qpast := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (-2, GKEK.Phase.mk 0 0)
        let U' := {z : ℝ × GKEK.Phase d |
          -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
        ContDiffOn ℝ 1 fδ U' → IntegrableOn (fun z => ‖GKEK.gradP fδ z‖) U' volume →
          let X := fun (z z' : ℝ × GKEK.Phase d) => z.2.q + ε • z'.2.p
          let W := fun (z z' : ℝ × GKEK.Phase d) =>
            (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
          let J₂ := fun (z z' : ℝ × GKEK.Phase d) =>
            fδ (z.1, GKEK.Phase.mk (X z z') z.2.p) -
              fδ (z.1, GKEK.Phase.mk (X z z') (W z z'))
          let J₄ := fun (z z' : ℝ × GKEK.Phase d) =>
            fδ (z'.1, GKEK.Phase.mk z'.2.q (W z z')) - fδ z'
          let A := fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
            |J₂ a.1 a.2| + |J₄ a.1 a.2|
          Integrable A ((volume.restrict Q).prod (volume.restrict Qpast)) ∧
            (∫ a, A a ∂((volume.restrict Q).prod (volume.restrict Qpast))) ≤
              C * ∫ z in U', ‖GKEK.gradP fδ z‖ ∂volume := by
  classical
  obtain ⟨C₂, hC₂, hJ₂⟩ := hpi_lintegral_j2_path_le (d := d)
  obtain ⟨C₄, hC₄, hJ₄⟩ := hpi_lintegral_j4_path_le (d := d)
  let C : ℝ := 4 * (C₂ + C₄)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε η hε hε1 hη hη1 fδ
  dsimp only
  intro hfδ hgrad
  let Q : Set (hpiVelocitySpace d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}
  let Qpast : Set (hpiVelocitySpace d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)
  let U : Set (hpiVelocitySpace d) :=
    {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
  let μ : Measure (hpiVelocitySpace d × hpiVelocitySpace d) :=
    (volume.restrict Q).prod (volume.restrict Qpast)
  let gradNorm : hpiVelocitySpace d → ℝ := fun z => ‖GKEK.gradP fδ z‖
  let gradExt : hpiVelocitySpace d → ℝ := U.piecewise gradNorm 0
  let fExt : hpiVelocitySpace d → ℝ := U.piecewise fδ 0
  let H : hpiVelocitySpace d → ℝ≥0∞ := fun z => ENNReal.ofReal (gradExt z)
  let K₂ : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ → ℝ :=
    fun a => gradExt (hpiVelocityJ2Path ε a.1 a.2)
  let K₄ : (hpiVelocitySpace d × hpiVelocitySpace d) × ℝ → ℝ :=
    fun a => gradExt (hpiVelocityJ4Path ε a.1 a.2)
  let F₂ : hpiVelocitySpace d × hpiVelocitySpace d → ℝ :=
    fun a => ∫ τ in Set.Icc (0 : ℝ) 1, K₂ (a, τ) ∂volume
  let F₄ : hpiVelocitySpace d × hpiVelocitySpace d → ℝ :=
    fun a => ∫ τ in Set.Icc (0 : ℝ) 1, K₄ (a, τ) ∂volume
  let J₂ : hpiVelocitySpace d → hpiVelocitySpace d → ℝ := fun z z' =>
    fδ (z.1, GKEK.Phase.mk (z.2.q + ε • z'.2.p) z.2.p) -
      fδ (z.1, GKEK.Phase.mk (z.2.q + ε • z'.2.p)
        ((z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q)))
  let J₄ : hpiVelocitySpace d → hpiVelocitySpace d → ℝ := fun z z' =>
    fδ (z'.1, GKEK.Phase.mk z'.2.q
      ((z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q))) - fδ z'
  let A : hpiVelocitySpace d × hpiVelocitySpace d → ℝ := fun a =>
    |J₂ a.1 a.2| + |J₄ a.1 a.2|
  have hUopen : IsOpen U := by
    dsimp [U]
    exact hpiVelocityBoxOpen η
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hgradCont : ContinuousOn gradNorm U := by
    dsimp [gradNorm, U]
    exact hpi_continuousOn_norm_gradP fδ _ hUopen hfδ
  have hgradExtMeas : Measurable gradExt := by
    dsimp [gradExt]
    exact ContinuousOn.measurable_piecewise hgradCont continuousOn_const hUmeas
  have hfExtMeas : Measurable fExt := by
    dsimp [fExt]
    exact ContinuousOn.measurable_piecewise hfδ.continuousOn continuousOn_const hUmeas
  have hHmeas : Measurable H := ENNReal.measurable_ofReal.comp hgradExtMeas
  have hK₂meas : Measurable K₂ := by
    dsimp [K₂]
    exact hgradExtMeas.comp (hpiVelocityJ2PathMeasurable ε)
  have hK₄meas : Measurable K₄ := by
    dsimp [K₄]
    exact hgradExtMeas.comp (hpiVelocityJ4PathMeasurable ε)
  have hK₂nonneg : ∀ a, 0 ≤ K₂ a := by
    intro a
    by_cases ha : hpiVelocityJ2Path ε a.1 a.2 ∈ U
    · simp [K₂, gradExt, ha, gradNorm]
    · simp [K₂, gradExt, ha]
  have hK₄nonneg : ∀ a, 0 ≤ K₄ a := by
    intro a
    by_cases ha : hpiVelocityJ4Path ε a.1 a.2 ∈ U
    · simp [K₄, gradExt, ha, gradNorm]
    · simp [K₄, gradExt, ha]
  have hQmeas : MeasurableSet Q := by
    dsimp [Q]
    exact (hpiVelocityCylinderMeasurable 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)).inter (measurableSet_le measurable_fst measurable_const)
  have hQpastmeas : MeasurableSet Qpast := by
    dsimp [Qpast]
    exact hpiVelocityCylinderMeasurable 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)
  have hpairMeas : MeasurableSet {a : hpiVelocitySpace d × hpiVelocitySpace d |
      a.1 ∈ Q ∧ a.2 ∈ Qpast} :=
    (hQmeas.preimage measurable_fst).inter (hQpastmeas.preimage measurable_snd)
  have hpairMem : ∀ᵐ a ∂μ, a.1 ∈ Q ∧ a.2 ∈ Qpast := by
    rw [Measure.ae_prod_iff_ae_ae hpairMeas]
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    filter_upwards [ae_restrict_mem hQpastmeas] with z' hz'
    exact ⟨hz, hz'⟩
  have hgradIntegral : Integrable gradNorm (volume.restrict U) := by
    exact hgrad
  let I : ℝ := ∫ z in U, gradNorm z ∂volume
  have hI0 : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => norm_nonneg _)
  have hHlintegral : (∫⁻ z in U, H z ∂volume) = ENNReal.ofReal I := by
    calc
      (∫⁻ z in U, H z ∂volume) =
          ∫⁻ z, ENNReal.ofReal (gradNorm z) ∂(volume.restrict U) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem hUmeas] with z hz
            simp [H, gradExt, hz]
      _ = ENNReal.ofReal I := by
        dsimp [I]
        exact (ofReal_integral_eq_lintegral_ofReal hgradIntegral
          (Filter.Eventually.of_forall fun z => norm_nonneg _)).symm
  have hJ₂bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫⁻ a, ENNReal.ofReal (K₂ (a, τ)) ∂μ) ≤
        ENNReal.ofReal (C₂ * I) := by
    intro τ hτ
    have hraw := hJ₂ ε η τ hε hε1 hη hτ H hHmeas
    have hpathEq : (∫⁻ a, H (hpiVelocityJ2Path ε a τ) ∂μ) =
        ∫⁻ a, ENNReal.ofReal (K₂ (a, τ)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpairMem] with a ha
      rcases ha with ⟨ha₁, ha₂⟩
      have hseg := hpiTrajectoryVelocitySegments ε η hε hε1 hη hη1
        fδ (fun _ => 0) hfδ continuousOn_const a.1 ha₁.1 ha₁.2 a.2 ha₂
      rcases hseg with ⟨_, _, _, hpaths, _, _, _, _, _⟩
      rcases hpaths τ hτ with ⟨_, hγ₂, _⟩
      have hmem : hpiVelocityJ2Path ε a τ ∈ U := by
        simpa [hpiVelocityJ2Path, U] using hγ₂
      simp [H, K₂, gradExt, hmem]
    calc
      (∫⁻ a, ENNReal.ofReal (K₂ (a, τ)) ∂μ) =
          ∫⁻ a, H (hpiVelocityJ2Path ε a τ) ∂μ := hpathEq.symm
      _ ≤ ENNReal.ofReal C₂ * ∫⁻ z in U, H z ∂volume := by
          simpa [Q, Qpast, U, hpiVelocityJ2Path] using hraw
      _ = ENNReal.ofReal (C₂ * I) := by
          rw [hHlintegral, ENNReal.ofReal_mul (le_of_lt hC₂)]
  have hJ₄bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫⁻ a, ENNReal.ofReal (K₄ (a, τ)) ∂μ) ≤
        ENNReal.ofReal (C₄ * I) := by
    intro τ hτ
    have hraw := hJ₄ ε η τ hε hε1 hη hτ H hHmeas
    have hpathEq : (∫⁻ a, H (hpiVelocityJ4Path ε a τ) ∂μ) =
        ∫⁻ a, ENNReal.ofReal (K₄ (a, τ)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpairMem] with a ha
      rcases ha with ⟨ha₁, ha₂⟩
      have hseg := hpiTrajectoryVelocitySegments ε η hε hε1 hη hη1
        fδ (fun _ => 0) hfδ continuousOn_const a.1 ha₁.1 ha₁.2 a.2 ha₂
      rcases hseg with ⟨_, _, _, hpaths, _, _, _, _, _⟩
      rcases hpaths τ hτ with ⟨_, _, hγ₄⟩
      have hmem : hpiVelocityJ4Path ε a τ ∈ U := by
        simpa [hpiVelocityJ4Path, U] using hγ₄
      simp [H, K₄, gradExt, hmem]
    calc
      (∫⁻ a, ENNReal.ofReal (K₄ (a, τ)) ∂μ) =
          ∫⁻ a, H (hpiVelocityJ4Path ε a τ) ∂μ := hpathEq.symm
      _ ≤ ENNReal.ofReal C₄ * ∫⁻ z in U, H z ∂volume := by
          simpa [Q, Qpast, U, hpiVelocityJ4Path] using hraw
      _ = ENNReal.ofReal (C₄ * I) := by
          rw [hHlintegral, ENNReal.ofReal_mul (le_of_lt hC₄)]
  have hM₂ : 0 ≤ C₂ * I := mul_nonneg (le_of_lt hC₂) hI0
  have hM₄ : 0 ≤ C₄ * I := mul_nonneg (le_of_lt hC₄) hI0
  obtain ⟨hF₂int, hF₂bound⟩ :=
    hpi_integrable_pathAverage_of_lintegral_le μ K₂ hK₂meas hK₂nonneg
      (C₂ * I) hM₂ hJ₂bound
  obtain ⟨hF₄int, hF₄bound⟩ :=
    hpi_integrable_pathAverage_of_lintegral_le μ K₄ hK₄meas hK₄nonneg
      (C₄ * I) hM₄ hJ₄bound
  have hF₂integrable : Integrable F₂ μ := by
    simpa [F₂] using hF₂int
  have hF₄integrable : Integrable F₄ μ := by
    simpa [F₄] using hF₄int
  have hF₂total : (∫ a, F₂ a ∂μ) ≤ C₂ * I := by
    simpa [F₂] using hF₂bound
  have hF₄total : (∫ a, F₄ a ∂μ) ≤ C₄ * I := by
    simpa [F₄] using hF₄bound
  have hF₂nonneg : ∀ a, 0 ≤ F₂ a := by
    intro a
    exact setIntegral_nonneg measurableSet_Icc fun τ _ => hK₂nonneg (a, τ)
  have hF₄nonneg : ∀ a, 0 ≤ F₄ a := by
    intro a
    exact setIntegral_nonneg measurableSet_Icc fun τ _ => hK₄nonneg (a, τ)
  let Aext : hpiVelocitySpace d × hpiVelocitySpace d → ℝ := fun a =>
    |fExt (hpiVelocityJ2Path ε a 1) - fExt (hpiVelocityJ2Path ε a 0)| +
      |fExt (hpiVelocityJ4Path ε a 1) - fExt (hpiVelocityJ4Path ε a 0)|
  have hJ2oneMeas : Measurable (fun a : hpiVelocitySpace d × hpiVelocitySpace d =>
      hpiVelocityJ2Path ε a 1) := by
    exact (hpiVelocityJ2PathMeasurable ε).comp
      (measurable_id.prodMk measurable_const)
  have hJ20Meas : Measurable (fun a : hpiVelocitySpace d × hpiVelocitySpace d =>
      hpiVelocityJ2Path ε a 0) := by
    exact (hpiVelocityJ2PathMeasurable ε).comp
      (measurable_id.prodMk measurable_const)
  have hJ4oneMeas : Measurable (fun a : hpiVelocitySpace d × hpiVelocitySpace d =>
      hpiVelocityJ4Path ε a 1) := by
    exact (hpiVelocityJ4PathMeasurable ε).comp
      (measurable_id.prodMk measurable_const)
  have hJ40Meas : Measurable (fun a : hpiVelocitySpace d × hpiVelocitySpace d =>
      hpiVelocityJ4Path ε a 0) := by
    exact (hpiVelocityJ4PathMeasurable ε).comp
      (measurable_id.prodMk measurable_const)
  have hAextMeas : Measurable Aext := by
    dsimp [Aext]
    exact ((hfExtMeas.comp hJ2oneMeas).sub (hfExtMeas.comp hJ20Meas)).abs.add
      ((hfExtMeas.comp hJ4oneMeas).sub (hfExtMeas.comp hJ40Meas)).abs
  have hphaseMk_eq {z : hpiVelocitySpace d} :
      GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hAeq : A =ᵐ[μ] Aext := by
    filter_upwards [hpairMem] with a ha
    rcases ha with ⟨ha₁, ha₂⟩
    have hseg := hpiTrajectoryVelocitySegments ε η hε hε1 hη hη1
      fδ (fun _ => 0) hfδ continuousOn_const a.1 ha₁.1 ha₁.2 a.2 ha₂
    rcases hseg with ⟨_, _, _, hpaths, _, _, _, _, _⟩
    rcases hpaths 1 (by norm_num) with ⟨_, hγ₂₁, hγ₄₁⟩
    rcases hpaths 0 (by norm_num) with ⟨_, hγ₂₀, hγ₄₀⟩
    have hm₂₁ : hpiVelocityJ2Path ε a 1 ∈ U := by
      simpa [hpiVelocityJ2Path, U] using hγ₂₁
    have hm₂₀ : hpiVelocityJ2Path ε a 0 ∈ U := by
      simpa [hpiVelocityJ2Path, U] using hγ₂₀
    have hm₄₁ : hpiVelocityJ4Path ε a 1 ∈ U := by
      simpa [hpiVelocityJ4Path, U] using hγ₄₁
    have hm₄₀ : hpiVelocityJ4Path ε a 0 ∈ U := by
      simpa [hpiVelocityJ4Path, U] using hγ₄₀
    dsimp [A, Aext, J₂, J₄]
    rw [show fExt (hpiVelocityJ2Path ε a 1) =
          fδ (hpiVelocityJ2Path ε a 1) from by
          dsimp [fExt]
          exact Set.piecewise_eq_of_mem U fδ 0 hm₂₁,
        show fExt (hpiVelocityJ2Path ε a 0) =
          fδ (hpiVelocityJ2Path ε a 0) from by
          dsimp [fExt]
          exact Set.piecewise_eq_of_mem U fδ 0 hm₂₀,
        show fExt (hpiVelocityJ4Path ε a 1) =
          fδ (hpiVelocityJ4Path ε a 1) from by
          dsimp [fExt]
          exact Set.piecewise_eq_of_mem U fδ 0 hm₄₁,
        show fExt (hpiVelocityJ4Path ε a 0) =
          fδ (hpiVelocityJ4Path ε a 0) from by
          dsimp [fExt]
          exact Set.piecewise_eq_of_mem U fδ 0 hm₄₀]
    simp [hpiVelocityJ2Path, hpiVelocityJ4Path, hphaseMk_eq]
  have hAstrong : AEStronglyMeasurable A μ :=
    hAextMeas.aestronglyMeasurable.congr hAeq.symm
  have hdomInt : Integrable (fun a => 4 * (F₂ a + F₄ a)) μ := by
    simpa only [Pi.add_apply] using (hF₂integrable.add hF₄integrable).const_mul 4
  have hApoint : ∀ᵐ a ∂μ, ‖A a‖ ≤ 4 * (F₂ a + F₄ a) := by
    filter_upwards [hpairMem] with a ha
    rcases ha with ⟨ha₁, ha₂⟩
    have hseg := hpiTrajectoryVelocitySegments ε η hε hε1 hη hη1
      fδ (fun _ => 0) hfδ continuousOn_const a.1 ha₁.1 ha₁.2 a.2 ha₂
    rcases hseg with ⟨_, _, _, hpaths, _, _, _, hJ₂bound, hJ₄bound⟩
    have hpath₂eq : F₂ a =
        ∫ τ in Set.Icc (0 : ℝ) 1,
          ‖GKEK.gradP fδ (hpiVelocityJ2Path ε a τ)‖ ∂volume := by
      dsimp [F₂, K₂]
      apply setIntegral_congr_fun measurableSet_Icc
      intro τ hτ
      rcases hpaths τ hτ with ⟨_, hγ₂, _⟩
      have hmem : hpiVelocityJ2Path ε a τ ∈ U := by
        simpa [hpiVelocityJ2Path, U] using hγ₂
      change gradExt (hpiVelocityJ2Path ε a τ) = _
      rw [show gradExt (hpiVelocityJ2Path ε a τ) =
          gradNorm (hpiVelocityJ2Path ε a τ) from by
          dsimp [gradExt]
          exact Set.piecewise_eq_of_mem U gradNorm 0 hmem]
    have hpath₄eq : F₄ a =
        ∫ τ in Set.Icc (0 : ℝ) 1,
          ‖GKEK.gradP fδ (hpiVelocityJ4Path ε a τ)‖ ∂volume := by
      dsimp [F₄, K₄]
      apply setIntegral_congr_fun measurableSet_Icc
      intro τ hτ
      rcases hpaths τ hτ with ⟨_, _, hγ₄⟩
      have hmem : hpiVelocityJ4Path ε a τ ∈ U := by
        simpa [hpiVelocityJ4Path, U] using hγ₄
      change gradExt (hpiVelocityJ4Path ε a τ) = _
      rw [show gradExt (hpiVelocityJ4Path ε a τ) =
          gradNorm (hpiVelocityJ4Path ε a τ) from by
          dsimp [gradExt]
          exact Set.piecewise_eq_of_mem U gradNorm 0 hmem]
    have hJ₂' : |J₂ a.1 a.2| ≤ 4 * F₂ a := by
      rw [hpath₂eq]
      simpa [hpiVelocityJ2Path] using hJ₂bound
    have hJ₄' : |J₄ a.1 a.2| ≤ 4 * F₄ a := by
      rw [hpath₄eq]
      simpa [J₄, hpiVelocityJ4Path, hphaseMk_eq] using hJ₄bound
    have hAnonneg : 0 ≤ A a := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hAnonneg]
    dsimp [A]
    nlinarith [hJ₂', hJ₄']
  have hAint : Integrable A μ := Integrable.mono' hdomInt hAstrong hApoint
  have hA_le : A ≤ᵐ[μ] fun a => 4 * (F₂ a + F₄ a) := by
    filter_upwards [hApoint] with a ha
    exact (le_abs_self _).trans ha
  refine ⟨?_, ?_⟩
  · simpa [A, J₂, J₄, μ, Q, Qpast] using hAint
  · have htotal := integral_mono_ae hAint hdomInt hA_le
    have hdomIntegral : (∫ a, 4 * (F₂ a + F₄ a) ∂μ) =
        4 * ((∫ a, F₂ a ∂μ) + (∫ a, F₄ a ∂μ)) := by
      calc
        _ = ∫ a, (4 * F₂ a + 4 * F₄ a) ∂μ := by
          congr 1
          funext a
          ring
        _ = (∫ a, 4 * F₂ a ∂μ) + ∫ a, 4 * F₄ a ∂μ := integral_add
          (hF₂integrable.const_mul 4) (hF₄integrable.const_mul 4)
        _ = _ := by rw [integral_const_mul, integral_const_mul]; ring
    calc
      (∫ a, A a ∂μ) ≤ ∫ a, 4 * (F₂ a + F₄ a) ∂μ := htotal
      _ = 4 * ((∫ a, F₂ a ∂μ) + (∫ a, F₄ a ∂μ)) := hdomIntegral
      _ ≤ 4 * (C₂ * I + C₄ * I) :=
        mul_le_mul_of_nonneg_left (add_le_add hF₂total hF₄total) (by norm_num)
      _ = C * I := by dsimp [C]; ring

end

end GKEK.Internal.Regularity

end
