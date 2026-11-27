/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPI.SmoothAverage
public import GeometricKineticEK.Helper.Regularity.KrPropHPI.ShiftError
public import GeometricKineticEK.Helper.Regularity.KrPropHPI.AverageError
public import GeometricKineticEK.Helper.Regularity.KrPropHPI.L2Error
public import GeometricKineticEK.Helper.Regularity.KrPropHPI.SmoothingL2

/-! # Rough-data weighted-average estimate for the kinetic Poincaré inequality -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private def hpiRoughRegion {d : ℕ} (η : ℝ) : Set (ℝ × GKEK.Phase d) :=
  {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}

private def hpiRoughPresent {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)

private def hpiRoughPast {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (d := d) 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)

private def hpiRoughTruncatedPresent {d : ℕ} (η : ℝ) : Set (ℝ × GKEK.Phase d) :=
  hpiRoughPresent ∩ {z | z.1 ≤ -η}

private def hpiRoughPhaseCoordEquiv {d : ℕ} :
    GKEK.Phase d ≃L[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)

private def hpiRoughPhaseQCLM {d : ℕ} : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    (hpiRoughPhaseCoordEquiv.toContinuousLinearMap)

private def hpiRoughPhasePCLM {d : ℕ} : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    (hpiRoughPhaseCoordEquiv.toContinuousLinearMap)

private theorem hpiRoughPhaseQContinuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.q) := by
  apply hpiRoughPhaseQCLM.continuous.congr
  intro x
  simp [hpiRoughPhaseQCLM, hpiRoughPhaseCoordEquiv, GKEK.Phase.q]

private theorem hpiRoughPhasePContinuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.p) := by
  apply hpiRoughPhasePCLM.continuous.congr
  intro x
  simp [hpiRoughPhasePCLM, hpiRoughPhaseCoordEquiv, GKEK.Phase.p]

private theorem hpiRoughPresentSubset {d : ℕ} {η : ℝ} (hη : 0 < η) :
    hpiRoughTruncatedPresent (d := d) η ⊆ hpiRoughRegion (d := d) η := by
  intro z hz
  rcases hz with ⟨hzQ, hzη⟩
  change z.1 ≤ -η at hzη
  simp only [hpiRoughPresent, GKEK.kineticCylinder, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk] at hzQ
  change -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4
  rcases hzQ with ⟨ht₀, ht₁, hq, hp⟩
  have hq' : ‖z.2.q‖ < 1 := by simpa [GKEK.Phase.q] using hq
  have hp' : ‖z.2.p‖ < 1 := by simpa [GKEK.Phase.p] using hp
  refine ⟨by linarith, ?_, hq'.trans (by norm_num), hp'.trans (by norm_num)⟩
  linarith

private theorem hpiRoughPastSubset {d : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    hpiRoughPast (d := d) ⊆ hpiRoughRegion (d := d) η := by
  intro z hz
  simp only [hpiRoughPast, GKEK.kineticCylinder, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk] at hz
  change -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4
  rcases hz with ⟨ht₀, ht₁, hq, hp⟩
  have hq' : ‖z.2.q‖ < 1 := by simpa [GKEK.Phase.q] using hq
  have hp' : ‖z.2.p‖ < 1 := by simpa [GKEK.Phase.p] using hp
  refine ⟨by linarith, ?_, hq'.trans (by norm_num), hp'.trans (by norm_num)⟩
  linarith

private theorem hpiRoughCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    hpiRoughPhaseQContinuous.comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    hpiRoughPhasePContinuous.comp continuous_snd
  have hpos : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖) := by
    exact ((hq.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)).norm
  have hmom : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖) :=
    (hp.sub continuous_const).norm
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const continuous_fst.measurable).inter
    ((measurableSet_le continuous_fst.measurable measurable_const).inter
      ((measurableSet_lt hpos.measurable measurable_const).inter
        (measurableSet_lt hmom.measurable measurable_const)))

private theorem hpiRoughPastPositive {d : ℕ} : 0 < volume (hpiRoughPast (d := d)) := by
  let c : ℝ × GKEK.Phase d := (-5 / 2, GKEK.Phase.mk 0 0)
  have hball : Metric.ball c (1 / 4 : ℝ) ⊆ hpiRoughPast := by
    intro z hz
    have hz' : max ‖(z - c).1‖ ‖(z - c).2‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hz
    have ht0 : |z.1 + 5 / 2| < 1 / 4 := by
      have h := (le_max_left ‖(z - c).1‖ ‖(z - c).2‖).trans_lt hz'
      have h' : |(z - c).1| < 1 / 4 := by simpa [Real.norm_eq_abs] using h
      have heq : (z - c).1 = z.1 + 5 / 2 := by simp [c]; ring
      simpa [heq] using h'
    have hp0 : ‖z.2‖ < 1 / 4 := by
      have h := (le_max_right ‖(z - c).1‖ ‖(z - c).2‖).trans_lt hz'
      have hc : c.2 = 0 := by
        apply WithLp.ofLp_injective 2
        simp [c, GKEK.Phase.mk]
      simpa [hc] using h
    have hq : ‖z.2.q‖ < 1 := by
      exact (WithLp.norm_fst_le (p := 2) (α := GKEK.Pos d)
        (β := GKEK.Pos d) z.2).trans_lt (by linarith)
    have hv : ‖z.2.p‖ < 1 := by
      exact (WithLp.norm_snd_le (p := 2) (α := GKEK.Pos d)
        (β := GKEK.Pos d) z.2).trans_lt (by linarith)
    simp only [hpiRoughPast, GKEK.kineticCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp, one_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := (abs_lt.mp ht0).1
      linarith
    · have h := (abs_lt.mp ht0).2
      linarith
    · simpa [GKEK.Phase.q] using hq
    · simpa [GKEK.Phase.p] using hv
  exact (Metric.measure_ball_pos volume c (by norm_num)).trans_le (measure_mono hball)

private theorem hpiRoughNormIntegrableOfMemLp2 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ]
    (g : α → E) (hg : MemLp g 2 μ) : Integrable (fun x => ‖g x‖) μ := by
  have hg1 : MemLp g 1 μ := hg.mono_exponent (by norm_num)
  exact (hg1.integrable (by norm_num)).norm

set_option maxHeartbeats 400000 in
-- The frozen target's dependent binder chain exceeds Lean's default heartbeat budget.
/-- A step in the proof of the kinetic Poincaré inequality with error, the rough-data
weighted-average estimate. -/
theorem hpi_rough_weighted_average {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε η Cϕ : ℝ), 0 < ε → ε < 1 → 0 < η → η < 1 → 0 < Cϕ →
        ∀ (U : Set (ℝ × GKEK.Phase d)) (_hU : IsOpen U) (lam Λ : ℝ)
          (A : (ℝ × GKEK.Phase d) → (GKEK.Pos d) →L[ℝ] (GKEK.Pos d))
          (B : (ℝ × GKEK.Phase d) → GKEK.Pos d)
          (f : (ℝ × GKEK.Phase d) → ℝ) (G : (ℝ × GKEK.Phase d) → GKEK.Pos d),
          CoefficientClass lam Λ A B (fun _ => 0) →
          GKEK.WeakSubsolutionWithGradient U A B (fun _ => 0) f G →
          ∀ (ρ : (ℝ × GKEK.Phase d → ℝ))
            (_hρsmooth : ContDiff ℝ ∞ ρ) (_hρc : HasCompactSupport ρ)
            (_hρnonneg : ∀ z, 0 ≤ ρ z) (_hρmass : (∫ z, ρ z ∂volume) = 1)
            (ϕ : GKEK.Phase d → ℝ) (_hϕsmooth : ContDiff ℝ ∞ ϕ)
            (_hϕc : HasCompactSupport ϕ)
            (_hϕsupp : Function.support ϕ ⊆
              {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1})
            (_hϕrange : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ 1)
            (_hϕsymm : ∀ y w : GKEK.Pos d,
              ϕ (GKEK.Phase.mk y w) = ϕ (GKEK.Phase.mk w y))
            (_hϕgrad : ∀ y, ‖fderiv ℝ ϕ y‖ ≤ Cϕ / ε),
            let E : Set (ℝ × GKEK.Phase d) :=
              GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}
            let Qpast : Set (ℝ × GKEK.Phase d) :=
              GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (-2, GKEK.Phase.mk 0 0)
            let V : Set (ℝ × GKEK.Phase d) :=
              {z : ℝ × GKEK.Phase d | -4 < z.1 ∧ z.1 < -η / 2 ∧
                ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
            let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
            let F : (ℝ × GKEK.Phase d) → GKEK.Pos d := fun z => A z (G z)
            let b : (ℝ × GKEK.Phase d) → ℝ := fun z => inner ℝ (B z) (G z)
            IsCompact (closure V) → closure V ⊆ U →
              IntegrableOn (fun z => ‖F z‖) V volume ∧
              IntegrableOn (fun z => |b z|) V volume ∧
              (∫ z in E,
                max ((∫ z' in Qpast, (f z - f z') * ϕ z'.2 ∂volume) /
                  (volume Qpast).toReal) 0 ∂volume) ≤
                C * ((∫ z in E, ∫ w in B₁,
                    |f (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - f z| ∂volume
                      ∂volume) +
                  (∫ z in V, ‖G z‖ ∂volume) +
                  (∫ z in V, |b z| ∂volume) +
                  Cϕ * ε ^ (-((d : ℝ) + 2)) * ∫ z in V, ‖F z‖ ∂volume) := by
  classical
  obtain ⟨C, hC, hSmooth⟩ := hpi_smooth_weighted_average (d := d)
  refine ⟨C, hC, ?_⟩
  intro ε η Cϕ hε hε1 hη hη1 hCϕ U hU lam Λ A B f G hcoef hweak
    ρ hρsmooth hρc hρnonneg hρmass ϕ hϕsmooth hϕc hϕsupp hϕrange hϕsymm hϕgrad
  dsimp only
  intro hVcompact hVU
  let E : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}
  let Qpast : Set (ℝ × GKEK.Phase d) := hpiRoughPast
  let V : Set (ℝ × GKEK.Phase d) := hpiRoughRegion η
  let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
  let F : (ℝ × GKEK.Phase d) → GKEK.Pos d := fun z => A z (G z)
  let b : (ℝ × GKEK.Phase d) → ℝ := fun z => inner ℝ (B z) (G z)
  let μV : Measure (ℝ × GKEK.Phase d) := volume.restrict V
  let μE : Measure (ℝ × GKEK.Phase d) := volume.restrict E
  let μQ : Measure (ℝ × GKEK.Phase d) := volume.restrict Qpast
  have hVopen : IsOpen V := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) :=
      hpiRoughPhaseQContinuous.comp continuous_snd |>.norm
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) :=
      hpiRoughPhasePContinuous.comp continuous_snd |>.norm
    dsimp [V, hpiRoughRegion]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
  have hVmeas : MeasurableSet V := hVopen.measurableSet
  have hVfinite : volume V < (⊤ : ℝ≥0∞) := by
    calc
      volume V ≤ volume (closure V) := measure_mono subset_closure
      _ < (⊤ : ℝ≥0∞) := hVcompact.measure_lt_top
  set_option linter.style.haveILetI false in
  letI instHpiRoughAverageFiniteV : IsFiniteMeasure μV := by
    constructor
    simpa [μV, Measure.restrict_apply hVmeas] using hVfinite
  have hEsub : E ⊆ V := by
    change hpiRoughTruncatedPresent (d := d) η ⊆ hpiRoughRegion (d := d) η
    exact hpiRoughPresentSubset hη
  have hQsub : Qpast ⊆ V := by
    change hpiRoughPast (d := d) ⊆ hpiRoughRegion (d := d) η
    exact hpiRoughPastSubset hη hη1
  have hEmeas : MeasurableSet E := by
    dsimp [E, hpiRoughPresent, hpiRoughTruncatedPresent]
    exact (hpiRoughCylinderMeasurable 1 (by norm_num) _).inter
      (measurableSet_le continuous_fst.measurable measurable_const)
  have hQmeas : MeasurableSet Qpast := by
    change MeasurableSet (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0))
    exact hpiRoughCylinderMeasurable 1 (by norm_num) _
  have hEfinite : volume E < (⊤ : ℝ≥0∞) := (measure_mono hEsub).trans_lt hVfinite
  have hQfinite : volume Qpast < (⊤ : ℝ≥0∞) := (measure_mono hQsub).trans_lt hVfinite
  set_option linter.style.haveILetI false in
  letI instHpiRoughAverageFiniteE : IsFiniteMeasure μE := by
    constructor
    simpa [μE, Measure.restrict_apply hEmeas] using hEfinite
  set_option linter.style.haveILetI false in
  letI instHpiRoughAverageFiniteQ : IsFiniteMeasure μQ := by
    constructor
    simpa [μQ, Measure.restrict_apply hQmeas] using hQfinite
  have hPastPos : 0 < volume Qpast := by
    change 0 < volume (hpiRoughPast (d := d))
    exact hpiRoughPastPositive
  have hPastTop : volume Qpast < (⊤ : ℝ≥0∞) := hQfinite
  let M : ℝ := (volume Qpast).toReal
  have hMpos : 0 < M := by
    dsimp [M]
    exact ENNReal.toReal_pos hPastPos.ne' hPastTop.ne
  have hVtoReal : 0 ≤ (volume V).toReal := ENNReal.toReal_nonneg
  let Rvol : ℝ := (volume V).toReal ^ (1 / 2 : ℝ)
  have hRvol : 0 ≤ Rvol := by positivity
  have hFbase : MemLp f 2 μV ∧ MemLp G 2 μV ∧ MemLp F 2 μV ∧
      MemLp b 2 μV ∧
      ∀ κ : ℝ≥0∞, 0 < κ →
        ∃ (u : ℝ × GKEK.Phase d → ℝ) (J : ℝ × GKEK.Phase d → GKEK.Pos d)
          (bₛ m : ℝ × GKEK.Phase d → ℝ),
          ContDiffOn ℝ 1 u V ∧ ContDiffOn ℝ 1 J V ∧ ContinuousOn bₛ V ∧
          (∀ z, 0 ≤ m z) ∧
          (∀ z ∈ V, GKEK.kineticTransport u z =
            (∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
              J (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)) +
              bₛ z - m z) ∧
          eLpNorm (fun z => u z - f z) 2 μV < κ ∧
          eLpNorm (fun z => GKEK.gradP u z - G z) 2 μV < κ ∧
          eLpNorm (fun z => J z - F z) 2 μV < κ ∧
          eLpNorm (fun z => bₛ z - b z) 2 μV < κ := by
    simpa [μV, F, b] using
      hpi_group_smoothing_l2 U V hU hVopen hVcompact hVU lam Λ A B f G
        hcoef hweak ρ hρsmooth hρc hρnonneg hρmass
  rcases hFbase with ⟨hfV, hGV, hFV, hbV, hsmoothing⟩
  have hFint : IntegrableOn (fun z => ‖F z‖) V volume := by
    have h := hpiRoughNormIntegrableOfMemLp2 F hFV
    change Integrable (fun z => ‖F z‖) μV
    exact h
  have hbInt : IntegrableOn (fun z => |b z|) V volume := by
    have h := hpiRoughNormIntegrableOfMemLp2 b hbV
    change Integrable (fun z => |b z|) μV
    simpa only [Real.norm_eq_abs] using h
  have hψmeas : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => ϕ z.2) μQ :=
    (hϕsmooth.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have hψrange : ∀ᵐ z ∂μQ, 0 ≤ ϕ z.2 ∧ ϕ z.2 ≤ 1 := by
    filter_upwards [] with z
    exact hϕrange z.2
  have hQmass : (μQ Set.univ).toReal = M := by
    simp [μQ, M]
  have hEmass : (μE Set.univ).toReal = (volume E).toReal := by
    simp [μE]
  have hEmass_le : (μE Set.univ).toReal ≤ (volume V).toReal := by
    rw [hEmass]
    exact ENNReal.toReal_mono hVfinite.ne (measure_mono hEsub)
  have hBallMass : 0 ≤ (volume B₁).toReal := ENNReal.toReal_nonneg
  let Kavg : ℝ := (M + (volume V).toReal) / M
  let α : ℝ := Cϕ * ε ^ (-((d : ℝ) + 2))
  let ballMass : ℝ := (volume B₁).toReal
  have hKavg : 0 ≤ Kavg := by dsimp [Kavg]; positivity
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hballMass : 0 ≤ ballMass := by dsimp [ballMass]; exact hBallMass
  have hroughIntegrable : IntegrableOn f V volume := by
    have hf1 : MemLp f 1 μV := hfV.mono_exponent (by norm_num)
    exact hf1.integrable (by norm_num)
  let positionAvg : ((ℝ × GKEK.Phase d) → ℝ) → ℝ := fun g =>
    ∫ z in E, ∫ w in B₁,
      |g (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - g z| ∂volume ∂volume
  let weightedAvg : ((ℝ × GKEK.Phase d) → ℝ) → ℝ := fun g =>
    ∫ z in E,
      max ((∫ z' in Qpast, (g z - g z') * ϕ z'.2 ∂volume) / M) 0 ∂volume
  let gradAvg : ((ℝ × GKEK.Phase d) → ℝ) → ℝ := fun g =>
    ∫ z in V, ‖GKEK.gradP g z‖ ∂volume
  let gradG : ℝ := ∫ z in V, ‖G z‖ ∂volume
  let driftAvg : ((ℝ × GKEK.Phase d) → ℝ) → ℝ := fun g =>
    ∫ z in V, |g z| ∂volume
  let driftG : ℝ := ∫ z in V, |b z| ∂volume
  let fluxAvg : ((ℝ × GKEK.Phase d) → GKEK.Pos d) → ℝ := fun H =>
    ∫ z in V, ‖H z‖ ∂volume
  let fluxF : ℝ := ∫ z in V, ‖F z‖ ∂volume
  let main : ℝ := C * (positionAvg f + gradG + driftG + α * fluxF)
  refine ⟨hFint, hbInt, ?_⟩
  change weightedAvg f ≤ main
  apply le_of_forall_pos_le_add
  intro r hr
  let Ktotal : ℝ := Kavg * Rvol + C * Rvol * (2 * ballMass + 2 + α)
  have hKtotal : 0 ≤ Ktotal := by dsimp [Ktotal]; positivity
  let δ : ℝ := r / (Ktotal + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hr (by positivity)
  let κ : ℝ≥0∞ := ENNReal.ofReal δ
  have hκ : 0 < κ := by dsimp [κ]; exact ENNReal.ofReal_pos.mpr hδ
  obtain ⟨u, J, bₛ, m, huC1, hJC1, hbₛcont, hmnonneg, htransport,
      huErr, hgradErr, hJErr, hbErr⟩ := hsmoothing κ hκ
  let gradU : ℝ := gradAvg u
  let driftU : ℝ := driftAvg bₛ
  let fluxJ : ℝ := fluxAvg J
  have huErrLp : MemLp (fun z => u z - f z) 2 μV := by
    exact lt_trans huErr ENNReal.ofReal_lt_top
  have hgradErrLp : MemLp (fun z => GKEK.gradP u z - G z) 2 μV := by
    exact lt_trans hgradErr ENNReal.ofReal_lt_top
  have hJErrLp : MemLp (fun z => J z - F z) 2 μV := by
    exact lt_trans hJErr ENNReal.ofReal_lt_top
  have hbErrLp : MemLp (fun z => bₛ z - b z) 2 μV := by
    exact lt_trans hbErr ENNReal.ofReal_lt_top
  have huLp : MemLp u 2 μV := by
    have h := huErrLp.add hfV
    have heq : (fun z => u z - f z) + f = u := by
      funext z
      exact sub_add_cancel _ _
    rw [← heq]
    exact h
  have hgradLp : MemLp (fun z => GKEK.gradP u z) 2 μV := by
    have h := hgradErrLp.add hGV
    have heq : (fun z => GKEK.gradP u z - G z) + G =
        (fun z => GKEK.gradP u z) := by
      funext z
      exact sub_add_cancel _ _
    rw [← heq]
    exact h
  have hJLp : MemLp J 2 μV := by
    have h := hJErrLp.add hFV
    have heq : (fun z => J z - F z) + F = J := by
      funext z
      exact sub_add_cancel _ _
    rw [← heq]
    exact h
  have hbₛLp : MemLp bₛ 2 μV := by
    have h := hbErrLp.add hbV
    have heq : (fun z => bₛ z - b z) + b = bₛ := by
      funext z
      exact sub_add_cancel _ _
    rw [← heq]
    exact h
  have huInt : IntegrableOn u V volume := by
    have huLp1 : MemLp u 1 μV := huLp.mono_exponent (by norm_num)
    change Integrable u μV
    exact huLp1.integrable (by norm_num)
  have hgradInt : IntegrableOn (fun z => ‖GKEK.gradP u z‖) V volume := by
    have h := hpiRoughNormIntegrableOfMemLp2 (GKEK.gradP u) hgradLp
    change Integrable (fun z => ‖GKEK.gradP u z‖) μV
    exact h
  have hJInt : IntegrableOn (fun z => ‖J z‖) V volume := by
    have h := hpiRoughNormIntegrableOfMemLp2 J hJLp
    change Integrable (fun z => ‖J z‖) μV
    exact h
  have hbₛInt : IntegrableOn (fun z => |bₛ z|) V volume := by
    have h := hpiRoughNormIntegrableOfMemLp2 bₛ hbₛLp
    change Integrable (fun z => |bₛ z|) μV
    simpa only [Real.norm_eq_abs] using h
  have hErrUInt : IntegrableOn (fun z => ‖u z - f z‖) V volume := by
    have hErrU1 : MemLp (fun z => u z - f z) 1 μV :=
      huErrLp.mono_exponent (by norm_num)
    have h := (hErrU1.integrable (by norm_num)).norm
    change Integrable (fun z => ‖u z - f z‖) μV
    exact h
  have hErrGradInt : IntegrableOn
      (fun z => ‖GKEK.gradP u z - G z‖) V volume := by
    have hErrGrad1 : MemLp (fun z => GKEK.gradP u z - G z) 1 μV :=
      hgradErrLp.mono_exponent (by norm_num)
    have h := (hErrGrad1.integrable (by norm_num)).norm
    change Integrable (fun z => ‖GKEK.gradP u z - G z‖) μV
    exact h
  have hErrJInt : IntegrableOn (fun z => ‖J z - F z‖) V volume := by
    have hErrJ1 : MemLp (fun z => J z - F z) 1 μV :=
      hJErrLp.mono_exponent (by norm_num)
    have h := (hErrJ1.integrable (by norm_num)).norm
    change Integrable (fun z => ‖J z - F z‖) μV
    exact h
  have hErrbInt : IntegrableOn (fun z => ‖bₛ z - b z‖) V volume := by
    have hErrb1 : MemLp (fun z => bₛ z - b z) 1 μV :=
      hbErrLp.mono_exponent (by norm_num)
    have h := (hErrb1.integrable (by norm_num)).norm
    change Integrable (fun z => ‖bₛ z - b z‖) μV
    exact h
  have hErrUL1 : (∫ z in V, ‖u z - f z‖ ∂volume) ≤ Rvol * δ := by
    have h := hpi_integral_norm_le_l2 (fun z => u z - f z) huErrLp
    have hnorm : (eLpNorm (fun z => u z - f z) 2 μV).toReal ≤ δ := by
      have hh := ENNReal.toReal_lt_of_lt_ofReal (by
        simpa [κ] using huErr)
      exact le_of_lt (by simpa [κ] using hh)
    calc
      _ = ∫ z, ‖u z - f z‖ ∂μV := rfl
      _ ≤ Rvol * (eLpNorm (fun z => u z - f z) 2 μV).toReal := by
        simpa [Rvol, μV] using h
      _ ≤ Rvol * δ := mul_le_mul_of_nonneg_left hnorm hRvol
  have hErrGradL1 : (∫ z in V, ‖GKEK.gradP u z - G z‖ ∂volume) ≤ Rvol * δ := by
    have h := hpi_integral_norm_le_l2 (fun z => GKEK.gradP u z - G z) hgradErrLp
    have hnorm : (eLpNorm (fun z => GKEK.gradP u z - G z) 2 μV).toReal ≤ δ := by
      have hh := ENNReal.toReal_lt_of_lt_ofReal (by
        simpa [κ] using hgradErr)
      exact le_of_lt (by simpa [κ] using hh)
    calc
      _ = ∫ z, ‖GKEK.gradP u z - G z‖ ∂μV := rfl
      _ ≤ Rvol * (eLpNorm (fun z => GKEK.gradP u z - G z) 2 μV).toReal := by
        simpa [Rvol, μV] using h
      _ ≤ Rvol * δ := mul_le_mul_of_nonneg_left hnorm hRvol
  have hErrJL1 : (∫ z in V, ‖J z - F z‖ ∂volume) ≤ Rvol * δ := by
    have h := hpi_integral_norm_le_l2 (fun z => J z - F z) hJErrLp
    have hnorm : (eLpNorm (fun z => J z - F z) 2 μV).toReal ≤ δ := by
      have hh := ENNReal.toReal_lt_of_lt_ofReal (by
        simpa [κ] using hJErr)
      exact le_of_lt (by simpa [κ] using hh)
    calc
      _ = ∫ z, ‖J z - F z‖ ∂μV := rfl
      _ ≤ Rvol * (eLpNorm (fun z => J z - F z) 2 μV).toReal := by
        simpa [Rvol, μV] using h
      _ ≤ Rvol * δ := mul_le_mul_of_nonneg_left hnorm hRvol
  have hErrbL1 : (∫ z in V, ‖bₛ z - b z‖ ∂volume) ≤ Rvol * δ := by
    have h := hpi_integral_norm_le_l2 (fun z => bₛ z - b z) hbErrLp
    have hnorm : (eLpNorm (fun z => bₛ z - b z) 2 μV).toReal ≤ δ := by
      have hh := ENNReal.toReal_lt_of_lt_ofReal (by
        simpa [κ] using hbErr)
      exact le_of_lt (by simpa [κ] using hh)
    calc
      _ = ∫ z, ‖bₛ z - b z‖ ∂μV := rfl
      _ ≤ Rvol * (eLpNorm (fun z => bₛ z - b z) 2 μV).toReal := by
        simpa [Rvol, μV] using h
      _ ≤ Rvol * δ := mul_le_mul_of_nonneg_left hnorm hRvol
  have huErrE : (∫ z in E, ‖u z - f z‖ ∂volume) ≤ Rvol * δ := by
    calc
      _ ≤ ∫ z in V, ‖u z - f z‖ ∂volume :=
        setIntegral_mono_set hErrUInt (ae_of_all _ (fun _ => norm_nonneg _))
          (ae_of_all _ (fun z hz => hEsub hz))
      _ ≤ Rvol * δ := hErrUL1
  have huErrQ : (∫ z in Qpast, ‖u z - f z‖ ∂volume) ≤ Rvol * δ := by
    calc
      _ ≤ ∫ z in V, ‖u z - f z‖ ∂volume :=
        setIntegral_mono_set hErrUInt (ae_of_all _ (fun _ => norm_nonneg _))
          (ae_of_all _ (fun z hz => hQsub hz))
      _ ≤ Rvol * δ := hErrUL1
  have hJ1 : IntegrableOn u V volume := huInt
  have hShift := hpi_position_average_le_add_l1_error ε η hε hε1 hη hη1 f u
    hroughIntegrable hJ1
  have hAvg := hSmooth ε η Cϕ hε hε1 hη hη1 hCϕ
    u J bₛ m ϕ hϕsmooth hϕc hϕsupp hϕrange hϕsymm hϕgrad huC1 hJC1 hbₛcont
    hmnonneg htransport hgradInt hJInt hbₛInt
  have hGradCmp : gradU ≤ gradG + Rvol * δ := by
    calc
      gradU = ∫ z, ‖GKEK.gradP u z‖ ∂μV := rfl
      _ ≤ ∫ z, (‖G z‖ + ‖GKEK.gradP u z - G z‖) ∂μV := by
        apply integral_mono_ae hgradInt
          ((hpiRoughNormIntegrableOfMemLp2 G hGV).add hErrGradInt)
        filter_upwards [] with z
        calc
          ‖GKEK.gradP u z‖ = ‖G z + (GKEK.gradP u z - G z)‖ := by abel
          _ ≤ ‖G z‖ + ‖GKEK.gradP u z - G z‖ := norm_add_le _ _
      _ = gradG + ∫ z in V, ‖GKEK.gradP u z - G z‖ ∂volume := by
        simp [gradG, μV, integral_add
          (hpiRoughNormIntegrableOfMemLp2 G hGV) hErrGradInt]
      _ ≤ gradG + Rvol * δ := by
        simpa [gradG] using add_le_add_left hErrGradL1 gradG
  have hbAbsInt : Integrable (fun z => |b z|) μV := by
    have h := hpiRoughNormIntegrableOfMemLp2 b hbV
    simpa only [Real.norm_eq_abs] using h
  have hDriftCmp : driftU ≤ driftG + Rvol * δ := by
    calc
      driftU = ∫ z, |bₛ z| ∂μV := rfl
      _ ≤ ∫ z, (|b z| + ‖bₛ z - b z‖) ∂μV := by
        apply integral_mono_ae hbₛInt (hbAbsInt.add hErrbInt)
        filter_upwards [] with z
        calc
          |bₛ z| = |b z + (bₛ z - b z)| := by ring_nf
          _ ≤ |b z| + ‖bₛ z - b z‖ := by
            rw [Real.norm_eq_abs]
            exact abs_add_le _ _
      _ = driftG + ∫ z in V, ‖bₛ z - b z‖ ∂volume := by
        change (∫ z, (|b z| + ‖bₛ z - b z‖) ∂μV) =
          (∫ z, |b z| ∂μV) + ∫ z, ‖bₛ z - b z‖ ∂μV
        rw [integral_add hbAbsInt hErrbInt]
      _ ≤ driftG + Rvol * δ := by
        simpa [driftG] using add_le_add_left hErrbL1 driftG
  have hFluxCmp : fluxJ ≤ fluxF + Rvol * δ := by
    calc
      fluxJ = ∫ z, ‖J z‖ ∂μV := rfl
      _ ≤ ∫ z, (‖F z‖ + ‖J z - F z‖) ∂μV := by
        apply integral_mono_ae hJInt
          ((hpiRoughNormIntegrableOfMemLp2 F hFV).add hErrJInt)
        filter_upwards [] with z
        calc
          ‖J z‖ = ‖F z + (J z - F z)‖ := by abel
          _ ≤ ‖F z‖ + ‖J z - F z‖ := norm_add_le _ _
      _ = fluxF + ∫ z in V, ‖J z - F z‖ ∂volume := by
        simp [fluxF, μV, integral_add
          (hpiRoughNormIntegrableOfMemLp2 F hFV) hErrJInt]
      _ ≤ fluxF + Rvol * δ := by
        simpa [add_comm] using add_le_add_left hErrJL1 fluxF
  have hShift' : positionAvg u ≤ positionAvg f +
      2 * ballMass * (∫ z in V, ‖u z - f z‖ ∂volume) := by
    simpa [positionAvg, E, V, B₁, ballMass, hpiRoughRegion,
      hpiRoughTruncatedPresent, hpiRoughPresent] using hShift
  have hShiftCmp : positionAvg u ≤ positionAvg f + 2 * ballMass * Rvol * δ := by
    calc
      positionAvg u ≤ positionAvg f +
          2 * ballMass * (∫ z in V, ‖u z - f z‖ ∂volume) := hShift'
      _ ≤ positionAvg f + 2 * ballMass * Rvol * δ := by
        calc
          _ ≤ positionAvg f + (2 * ballMass) * (Rvol * δ) :=
            by
              have hmul : (2 * ballMass) *
                    (∫ z in V, ‖u z - f z‖ ∂volume) ≤
                  (2 * ballMass) * (Rvol * δ) :=
                mul_le_mul_of_nonneg_left hErrUL1
                  (mul_nonneg (by norm_num) (by positivity))
              calc
                positionAvg f + 2 * ballMass *
                    (∫ z in V, ‖u z - f z‖ ∂volume) =
                    (2 * ballMass) *
                      (∫ z in V, ‖u z - f z‖ ∂volume) + positionAvg f := by ring
                _ ≤ (2 * ballMass) * (Rvol * δ) + positionAvg f :=
                  add_le_add_left hmul (positionAvg f)
                _ = positionAvg f + (2 * ballMass) * (Rvol * δ) := by ring
          _ = positionAvg f + 2 * ballMass * Rvol * δ := by ring
  have hTermsCmp : positionAvg u + gradU + driftU + α * fluxJ ≤
      positionAvg f + gradG + driftG + α * fluxF +
        Rvol * δ * (2 * ballMass + 2 + α) := by
    calc
      positionAvg u + gradU + driftU + α * fluxJ ≤
          (positionAvg f + 2 * ballMass * Rvol * δ) +
            (gradG + Rvol * δ) + (driftG + Rvol * δ) +
            α * (fluxF + Rvol * δ) := by
        exact add_le_add (add_le_add (add_le_add hShiftCmp hGradCmp) hDriftCmp)
          (mul_le_mul_of_nonneg_left hFluxCmp hα)
      _ = positionAvg f + gradG + driftG + α * fluxF +
          Rvol * δ * (2 * ballMass + 2 + α) := by ring
  have hSmoothIneq : weightedAvg u ≤
      C * (positionAvg u + gradU + driftU + α * fluxJ) := by
    exact hAvg
  let ψ : (ℝ × GKEK.Phase d) → ℝ := fun z => ϕ z.2
  let avgFun : ((ℝ × GKEK.Phase d) → ℝ) → ℝ × GKEK.Phase d → ℝ := fun g z =>
    max ((∫ z', (g z - g z') * ψ z' ∂μQ) / M) 0
  have hWeightedAvgEq (g : ℝ × GKEK.Phase d → ℝ) :
      weightedAvg g = ∫ z, avgFun g z ∂μE := by
    change (∫ z, max ((∫ z', (g z - g z') * ψ z' ∂μQ) / M) 0 ∂μE) = _
    rfl
  have hfμE : Integrable f μE := by
    have hμ : μE ≤ μV := by
      simpa [μE, μV] using Measure.restrict_mono_set volume hEsub
    have hfE2 : MemLp f 2 μE := hfV.mono_measure hμ
    have hfE1 : MemLp f 1 μE := hfE2.mono_exponent (by norm_num)
    exact hfE1.integrable (by norm_num)
  have hfμQ : Integrable f μQ := by
    have hμ : μQ ≤ μV := by
      simpa [μQ, μV] using Measure.restrict_mono_set volume hQsub
    have hfQ2 : MemLp f 2 μQ := hfV.mono_measure hμ
    have hfQ1 : MemLp f 1 μQ := hfQ2.mono_exponent (by norm_num)
    exact hfQ1.integrable (by norm_num)
  have huμE : Integrable u μE := by
    have hμ : μE ≤ μV := by
      simpa [μE, μV] using Measure.restrict_mono_set volume hEsub
    have huE2 : MemLp u 2 μE := huLp.mono_measure hμ
    have huE1 : MemLp u 1 μE := huE2.mono_exponent (by norm_num)
    exact huE1.integrable (by norm_num)
  have huμQ : Integrable u μQ := by
    have hμ : μQ ≤ μV := by
      simpa [μQ, μV] using Measure.restrict_mono_set volume hQsub
    have huQ2 : MemLp u 2 μQ := huLp.mono_measure hμ
    have huQ1 : MemLp u 1 μQ := huQ2.mono_exponent (by norm_num)
    exact huQ1.integrable (by norm_num)
  have hAvgError := hpi_weighted_positive_average_l1 M hMpos ψ f u hψmeas hψrange
    hfμE hfμQ huμE huμQ
  have hAvgDiff : |weightedAvg f - weightedAvg u| ≤
      ((μQ Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μE) +
        (μE Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μQ)) / M := by
    have hbound : |(∫ z, avgFun f z ∂μE) - (∫ z, avgFun u z ∂μE)| ≤
        ((μQ Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μE) +
          (μE Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μQ)) / M := by
      simpa only [avgFun] using hAvgError.2.2
    rw [hWeightedAvgEq f, hWeightedAvgEq u]
    exact hbound
  have huErrμE : (∫ z, ‖f z - u z‖ ∂μE) ≤ Rvol * δ := by
    simpa [μE, norm_sub_rev] using huErrE
  have huErrμQ : (∫ z, ‖f z - u z‖ ∂μQ) ≤ Rvol * δ := by
    simpa [μQ, norm_sub_rev] using huErrQ
  have hAvgNumerator :
      (μQ Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μE) +
        (μE Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μQ) ≤
        (M + (volume V).toReal) * (Rvol * δ) := by
    rw [hQmass]
    calc
      M * (∫ z, ‖f z - u z‖ ∂μE) +
          (μE Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μQ) ≤
        M * (Rvol * δ) + (volume V).toReal * (Rvol * δ) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left huErrμE hMpos.le
          · exact le_trans
              (mul_le_mul_of_nonneg_left huErrμQ (ENNReal.toReal_nonneg))
              (mul_le_mul_of_nonneg_right hEmass_le (by positivity))
      _ = (M + (volume V).toReal) * (Rvol * δ) := by ring
  have hAvgErrorBound : |weightedAvg f - weightedAvg u| ≤ Kavg * Rvol * δ := by
    calc
      |weightedAvg f - weightedAvg u| ≤
          ((μQ Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μE) +
            (μE Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μQ)) / M := hAvgDiff
      _ ≤ ((M + (volume V).toReal) * (Rvol * δ)) / M :=
        div_le_div_of_nonneg_right hAvgNumerator hMpos.le
      _ = Kavg * Rvol * δ := by
        dsimp [Kavg]
        field_simp [ne_of_gt hMpos]
  have hWeightedCmp : weightedAvg f ≤ weightedAvg u + Kavg * Rvol * δ := by
    have h := (abs_le.mp hAvgErrorBound).2
    linarith
  have hRoughTarget : weightedAvg f ≤ main + r := by
    calc
      weightedAvg f ≤ weightedAvg u + Kavg * Rvol * δ := hWeightedCmp
      _ ≤ C * (positionAvg u + gradU + driftU + α * fluxJ) +
          Kavg * Rvol * δ := add_le_add hSmoothIneq (le_refl _)
      _ ≤ C * (positionAvg f + gradG + driftG + α * fluxF +
          Rvol * δ * (2 * ballMass + 2 + α)) + Kavg * Rvol * δ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hTermsCmp hC.le) (le_refl _)
      _ = main + Ktotal * δ := by
        dsimp [main, Ktotal]
        ring
      _ ≤ main + r := by
        have hden : 0 < Ktotal + 1 := by positivity
        have hfrac : Ktotal / (Ktotal + 1) ≤ 1 := by
          apply (div_le_iff₀ hden).2
          linarith [hKtotal]
        have hsmall : Ktotal * δ ≤ r := by
          calc
            Ktotal * δ = (Ktotal / (Ktotal + 1)) * r := by
              dsimp [δ]
              field_simp [ne_of_gt hden]
              
            _ ≤ 1 * r := mul_le_mul_of_nonneg_right hfrac hr.le
            _ = r := by ring
        exact add_le_add_right hsmall main
  simpa [main, weightedAvg, positionAvg, gradG, driftG, fluxF, α, E, Qpast,
    V, B₁, M, hpiRoughPast, hpiRoughRegion] using hRoughTarget

end GKEK.Internal.Regularity

end
