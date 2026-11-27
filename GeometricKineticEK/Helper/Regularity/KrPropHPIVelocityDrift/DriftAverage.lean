/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPITrajectory
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.DriftPath
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.PathAverage

/-! # Integrability of the averaged drift path -/

@[expose] public section

open MeasureTheory ENNReal

namespace GKEK.Internal.Regularity

private abbrev hpiDriftAverageSpace (d : ℕ) := ℝ × GKEK.Phase d

private theorem hpiDriftAveragePhaseCoordsMeasurable {d : ℕ} :
    Measurable (fun z : GKEK.Phase d => (z.q, z.p)) := by
  let e : GKEK.Phase d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toHomeomorph.toMeasurableEquiv
  have heq : (fun z : GKEK.Phase d => (z.q, z.p)) = e := by
    funext z
    rfl
  rw [heq]
  exact e.measurable

private theorem hpiDriftAveragePhaseMkMeasurable {d : ℕ} :
    Measurable (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Measurable (fun x => WithLp.toLp 2 x)
  exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).measurable

private theorem hpiDriftAverageContinuousPhaseQ {d : ℕ} :
    Continuous (fun z : hpiDriftAverageSpace d => z.2.q) := by
  change Continuous ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
  exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd

private theorem hpiDriftAverageContinuousPhaseP {d : ℕ} :
    Continuous (fun z : hpiDriftAverageSpace d => z.2.p) := by
  change Continuous ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
  exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd

private theorem hpiDriftAverageCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : hpiDriftAverageSpace d) :
    MeasurableSet (GKEK.kineticCylinder (d := d) r hr z₀) := by
  have hcoords : Measurable (fun z : hpiDriftAverageSpace d => (z.2.q, z.2.p)) :=
    hpiDriftAveragePhaseCoordsMeasurable.comp measurable_snd
  have hq : Measurable (fun z : hpiDriftAverageSpace d => z.2.q) :=
    measurable_fst.comp hcoords
  have hp : Measurable (fun z : hpiDriftAverageSpace d => z.2.p) :=
    measurable_snd.comp hcoords
  have htime : Measurable (fun z : hpiDriftAverageSpace d => z.1 - z₀.1) :=
    measurable_fst.sub measurable_const
  have hq' : Measurable (fun z : hpiDriftAverageSpace d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) :=
    (hq.sub measurable_const).sub (htime.smul_const z₀.2.p)
  have hp' : Measurable (fun z : hpiDriftAverageSpace d => z.2.p - z₀.2.p) :=
    hp.sub measurable_const
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (measurable_norm.comp hq') measurable_const).inter
        (measurableSet_lt (measurable_norm.comp hp') measurable_const)))

private theorem hpiDriftAverageInteriorOpen {d : ℕ} (η : ℝ) :
    IsOpen {z : hpiDriftAverageSpace d |
      -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4} := by
  have hq : Continuous (fun z : hpiDriftAverageSpace d => ‖z.2.q‖) := by
    change Continuous (fun z : hpiDriftAverageSpace d =>
      ‖WithLp.fst (p := 2) z.2‖)
    exact continuous_norm.comp
      ((WithLp.continuous_fst (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)).comp
        continuous_snd)
  have hp : Continuous (fun z : hpiDriftAverageSpace d => ‖z.2.p‖) := by
    change Continuous (fun z : hpiDriftAverageSpace d =>
      ‖WithLp.snd (p := 2) z.2‖)
    exact continuous_norm.comp
      ((WithLp.continuous_snd (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)).comp
        continuous_snd)
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))

/-- The velocity drift step in the proof of the kinetic Poincaré inequality with error. The
trajectory average of the drift is integrable on the present/past product cylinder, with its
integral bounded by the local drift integral. -/
theorem hpi_drift_average_integrable_bound {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε η : ℝ), 0 < ε → ε ≤ 1 → 0 < η → η < 1 →
      ∀ (Gδ : ℝ × GKEK.Phase d → ℝ),
        let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∩
          {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
        let Qpast := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (-2, GKEK.Phase.mk 0 0)
        let U' := {z : ℝ × GKEK.Phase d | -4 < z.1 ∧ z.1 < -η / 2 ∧
          ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
        ContinuousOn Gδ U' → IntegrableOn (fun z => |Gδ z|) U' volume →
          let X := fun (z z' : ℝ × GKEK.Phase d) => z.2.q + ε • z'.2.p
          let W := fun (z z' : ℝ × GKEK.Phase d) =>
            (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
          let D := fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
            ∫ τ in Set.Icc (0 : ℝ) 1,
              |Gδ (a.2.1 + τ * (a.1.1 - a.2.1),
                GKEK.Phase.mk (a.2.2.q + τ • (X a.1 a.2 - a.2.2.q))
                  (W a.1 a.2))| ∂volume
          Integrable D ((volume.restrict Q).prod (volume.restrict Qpast)) ∧
            (∫ a, D a ∂((volume.restrict Q).prod (volume.restrict Qpast))) ≤
              C * ∫ z in U', |Gδ z| ∂volume := by
  classical
  obtain ⟨C, hC, hCbound⟩ := hpi_lintegral_drift_path_le (d := d)
  refine ⟨C, hC, ?_⟩
  intro ε η hε hε1 hη hη1 Gδ
  dsimp only
  intro hGδ hGint
  let Q : Set (hpiDriftAverageSpace d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}
  let Qpast : Set (hpiDriftAverageSpace d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)
  let U : Set (hpiDriftAverageSpace d) :=
    {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
  let μ : Measure (hpiDriftAverageSpace d × hpiDriftAverageSpace d) :=
    (volume.restrict Q).prod (volume.restrict Qpast)
  let X : hpiDriftAverageSpace d → hpiDriftAverageSpace d → GKEK.Pos d :=
    fun z z' => z.2.q + ε • z'.2.p
  let W : hpiDriftAverageSpace d → hpiDriftAverageSpace d → GKEK.Pos d :=
    fun z z' => (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
  let γ : hpiDriftAverageSpace d × hpiDriftAverageSpace d → ℝ →
      hpiDriftAverageSpace d := fun a τ =>
    (a.2.1 + τ * (a.1.1 - a.2.1),
      GKEK.Phase.mk (a.2.2.q + τ • (X a.1 a.2 - a.2.2.q)) (W a.1 a.2)
    )
  let gExt : hpiDriftAverageSpace d → ℝ := U.piecewise (fun z => |Gδ z|) 0
  let H : hpiDriftAverageSpace d → ℝ≥0∞ := fun z => ENNReal.ofReal (gExt z)
  let K : (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ → ℝ :=
    fun b => gExt (γ b.1 b.2)
  let D : hpiDriftAverageSpace d × hpiDriftAverageSpace d → ℝ :=
    fun a => ∫ τ in Set.Icc (0 : ℝ) 1, |Gδ (γ a τ)| ∂volume
  have hUopen : IsOpen U := by
    dsimp [U]
    exact hpiDriftAverageInteriorOpen η
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hQmeas : MeasurableSet Q := by
    dsimp [Q]
    exact (hpiDriftAverageCylinderMeasurable 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)).inter
      (measurableSet_le measurable_fst measurable_const)
  have hQpastmeas : MeasurableSet Qpast := by
    dsimp [Qpast]
    exact hpiDriftAverageCylinderMeasurable 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)
  have hpairMeas : MeasurableSet {a : hpiDriftAverageSpace d ×
      hpiDriftAverageSpace d | a.1 ∈ Q ∧ a.2 ∈ Qpast} :=
    (hQmeas.preimage measurable_fst).inter (hQpastmeas.preimage measurable_snd)
  have hpairMem : ∀ᵐ a ∂μ, a.1 ∈ Q ∧ a.2 ∈ Qpast := by
    rw [Measure.ae_prod_iff_ae_ae hpairMeas]
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    filter_upwards [ae_restrict_mem hQpastmeas] with z' hz'
    exact ⟨hz, hz'⟩
  have hGextMeas : Measurable gExt := by
    dsimp [gExt]
    exact ContinuousOn.measurable_piecewise hGδ.abs continuousOn_const hUmeas
  have hHmeas : Measurable H := ENNReal.measurable_ofReal.comp hGextMeas
  have hGint' : Integrable (fun z : hpiDriftAverageSpace d => |Gδ z|)
      (volume.restrict U) := hGint
  let I : ℝ := ∫ z in U, |Gδ z| ∂volume
  have hI0 : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => abs_nonneg _)
  have hHlintegral : (∫⁻ z in U, H z ∂volume) = ENNReal.ofReal I := by
    calc
      (∫⁻ z in U, H z ∂volume) =
          ∫⁻ z, ENNReal.ofReal |Gδ z| ∂(volume.restrict U) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem hUmeas] with z hz
            simp [H, gExt, hz]
      _ = ENNReal.ofReal I := by
        dsimp [I]
        exact (ofReal_integral_eq_lintegral_ofReal hGint'
          (Filter.Eventually.of_forall fun z => abs_nonneg _)).symm
  have hKmeas : Measurable K := by
    have hq1 : Continuous (fun a :
        (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ => a.1.1.2.q) :=
      hpiDriftAverageContinuousPhaseQ.comp (continuous_fst.comp continuous_fst)
    have hq2 : Continuous (fun a :
        (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ => a.1.2.2.q) :=
      hpiDriftAverageContinuousPhaseQ.comp (continuous_snd.comp continuous_fst)
    have hp2 : Continuous (fun a :
        (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ => a.1.2.2.p) :=
      hpiDriftAverageContinuousPhaseP.comp (continuous_snd.comp continuous_fst)
    have hbase : Continuous (fun a :
        (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ =>
          a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q) :=
      (hq1.add ((continuous_const : Continuous (fun _ :
        (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ => ε)).smul hp2)).sub hq2
    have hq : Continuous (fun a :
        (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ =>
          a.1.2.2.q + a.2 •
            (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q)) :=
      hq2.add (continuous_snd.smul hbase)
    have hgap : Measurable (fun a :
        (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ =>
          a.1.1.1 - a.1.2.1) := by fun_prop
    have hp : Measurable (fun a :
        (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ =>
          (a.1.1.1 - a.1.2.1)⁻¹ •
            (a.1.1.2.q + ε • a.1.2.2.p - a.1.2.2.q)) := by fun_prop
    have hphase := hpiDriftAveragePhaseMkMeasurable.comp (hq.measurable.prodMk hp)
    have ht : Measurable (fun a :
        (hpiDriftAverageSpace d × hpiDriftAverageSpace d) × ℝ =>
          a.1.2.1 + a.2 * (a.1.1.1 - a.1.2.1)) := by fun_prop
    dsimp [K, γ, X, W]
    exact hGextMeas.comp (ht.prodMk hphase)
  have hKnonneg : ∀ b, 0 ≤ K b := by
    intro b
    by_cases hb : γ b.1 b.2 ∈ U
    · simp [K, gExt, hb]
    · simp [K, gExt, hb]
  have hγmem (a : hpiDriftAverageSpace d × hpiDriftAverageSpace d)
      (ha : a.1 ∈ Q ∧ a.2 ∈ Qpast) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      γ a τ ∈ U := by
    rcases ha with ⟨hz, hz'⟩
    rcases hz with ⟨hz, hzη⟩
    have hseg := hpiTrajectoryVelocitySegments ε η hε hε1 hη hη1
      (fun _ : hpiDriftAverageSpace d => 0) Gδ (by fun_prop) hGδ
      a.1 hz hzη a.2 hz'
    rcases hseg with ⟨_, _, _, hpaths, _, _, _, _, _⟩
    simpa [γ, X, W, U] using (hpaths τ hτ).1
  have hpathEq (a : hpiDriftAverageSpace d × hpiDriftAverageSpace d)
      (ha : a.1 ∈ Q ∧ a.2 ∈ Qpast) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      ENNReal.ofReal (K (a, τ)) = H (γ a τ) := by
    rfl
  have hDae : D =ᵐ[μ] (fun a => ∫ τ in Set.Icc (0 : ℝ) 1,
      K (a, τ) ∂volume) := by
    filter_upwards [hpairMem] with a ha
    apply setIntegral_congr_fun measurableSet_Icc
    intro τ hτ
    have hmem := hγmem a ha τ hτ
    simp [K, gExt, hmem]
  have hKbound : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫⁻ b, ENNReal.ofReal (K (b, τ)) ∂μ) ≤ ENNReal.ofReal (C * I) := by
    intro τ hτ
    have hraw := hCbound ε η τ hε hε1 hη hτ H hHmeas
    calc
      (∫⁻ b, ENNReal.ofReal (K (b, τ)) ∂μ) =
          ∫⁻ a, H (γ a τ) ∂μ := by
            apply lintegral_congr_ae
            filter_upwards [hpairMem] with a ha
            exact hpathEq a ha τ hτ
      _ ≤ ENNReal.ofReal C * ∫⁻ z in U, H z ∂volume := by
        simpa [Q, Qpast, U, X, W, γ, μ] using hraw
      _ = ENNReal.ofReal (C * I) := by
        rw [hHlintegral, ENNReal.ofReal_mul (le_of_lt hC)]
  have hM0 : 0 ≤ C * I := mul_nonneg (le_of_lt hC) hI0
  obtain ⟨hDint, hDbound⟩ :=
    hpi_integrable_pathAverage_of_lintegral_le μ K hKmeas hKnonneg
      (C * I) hM0 hKbound
  constructor
  · exact hDint.congr hDae.symm
  · calc
      (∫ a, D a ∂μ) = ∫ a, (∫ τ in Set.Icc (0 : ℝ) 1,
          K (a, τ) ∂volume) ∂μ := integral_congr_ae hDae
      _ ≤ C * I := hDbound

end GKEK.Internal.Regularity

end
