/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.AffinePair
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.BoxCoordinates
import Mathlib

/-! # Space-time change of variables for the HPI velocity drift -/

@[expose] public section

open MeasureTheory ENNReal

namespace GKEK.Internal.Regularity

noncomputable section

private theorem hpiDriftContinuousPhaseMk {d : ℕ} :
    Continuous (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Continuous (fun x => WithLp.toLp 2 x)
  exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem hpiDriftContinuousPhaseQ {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
  change Continuous ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
  exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd

private theorem hpiDriftContinuousPhaseP {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
  change Continuous ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
  exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd

private abbrev hpiDriftBall (d : ℕ) (r : ℝ) : Set (GKEK.Pos d) := Metric.ball 0 r

private theorem hpiDriftCylinderPresent {d : ℕ} (η : ℝ) (hη : 0 < η) :
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) ∩
        {z : ℝ × GKEK.Phase d | z.1 ≤ -η} =
      {z | z.1 ∈ Set.Ioc (-1 : ℝ) (-η) ∧ z.2.q ∈ hpiDriftBall d 1 ∧
        z.2.p ∈ hpiDriftBall d 1} := by
  ext z
  simp only [GKEK.kineticCylinder, hpiDriftBall, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_Ioc, Metric.mem_ball, dist_zero_right,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, zero_sub, one_pow,
    sub_zero, smul_zero]
  constructor
  · rintro ⟨⟨ht, _, hq, hp⟩, htη⟩
    exact ⟨⟨ht, htη⟩, hq, hp⟩
  · rintro ⟨⟨ht, htη⟩, hq, hp⟩
    refine ⟨⟨ht, ?_, hq, hp⟩, htη⟩
    linarith

private theorem hpiDriftCylinderPast {d : ℕ} :
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (-2, GKEK.Phase.mk 0 0) =
      {z | z.1 ∈ Set.Ioc (-3 : ℝ) (-2) ∧ z.2.q ∈ hpiDriftBall d 1 ∧
        z.2.p ∈ hpiDriftBall d 1} := by
  ext z
  simp only [GKEK.kineticCylinder, hpiDriftBall, Set.mem_Ioc, Metric.mem_ball,
    dist_zero_right, Set.mem_ofPred_eq, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
    one_pow, sub_zero, smul_zero]
  constructor
  · rintro ⟨ht, hle, hq, hp⟩
    exact ⟨⟨by linarith, hle⟩, hq, hp⟩
  · rintro ⟨⟨ht, hle⟩, hq, hp⟩
    exact ⟨by linarith, hle, hq, hp⟩

private theorem hpiDriftSpatialMapsTo {d : ℕ} (ε gap τ : ℝ) (w : GKEK.Pos d)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1) (hwBall : w ∈ hpiDriftBall d 1)
    (hgap : 1 ≤ gap)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    Set.MapsTo
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        (z.1 + (τ * gap) • (gap⁻¹ • (z.2 - z.1 + ε • w)),
          gap⁻¹ • (z.2 - z.1 + ε • w)))
      (hpiDriftBall d 1 ×ˢ hpiDriftBall d 1)
      (hpiDriftBall d 2 ×ˢ hpiDriftBall d 3) := by
  intro z hz
  rcases hz with ⟨hy, hx⟩
  have hyNorm : ‖z.1‖ < 1 := by
    simpa [hpiDriftBall, Metric.mem_ball, dist_eq_norm] using hy
  have hxNorm : ‖z.2‖ < 1 := by
    simpa [hpiDriftBall, Metric.mem_ball, dist_eq_norm] using hx
  have hwNorm : ‖w‖ < 1 := by
    simpa [hpiDriftBall, Metric.mem_ball, dist_eq_norm] using hwBall
  simp only [Set.mem_prod]
  have hgap_pos : 0 < gap := by linarith
  have hεw : ‖ε • w‖ < 1 := by
    have hεabs : |ε| ≤ 1 := by
      rw [abs_of_nonneg hε₀]
      exact hε
    calc
      ‖ε • w‖ = |ε| * ‖w‖ := norm_smul _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hεabs (norm_nonneg _)
      _ < 1 := by simpa using hwNorm
  have hxw : ‖z.2 + ε • w‖ < 2 := by
    calc
      ‖z.2 + ε • w‖ ≤ ‖z.2‖ + ‖ε • w‖ := norm_add_le _ _
      _ < 2 := by linarith [hxNorm, hεw]
  have hnum : ‖z.2 - z.1 + ε • w‖ < 3 := by
    calc
      ‖z.2 - z.1 + ε • w‖ ≤ ‖z.2‖ + ‖z.1‖ + ‖ε • w‖ := by
        calc
          _ ≤ ‖z.2 - z.1‖ + ‖ε • w‖ := norm_add_le _ _
          _ ≤ ‖z.2‖ + ‖z.1‖ + ‖ε • w‖ := by gcongr; exact norm_sub_le _ _
      _ < 3 := by linarith [hyNorm, hxNorm, hεw]
  have hinv : |gap⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hgap_pos)]
    exact (inv_le_one₀ hgap_pos).2 (by linarith)
  have hmul : |gap⁻¹| * ‖z.2 - z.1 + ε • w‖ < 3 := by
    calc
      |gap⁻¹| * ‖z.2 - z.1 + ε • w‖ ≤
          1 * ‖z.2 - z.1 + ε • w‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ < 3 := by simpa using hnum
  have hvel : ‖gap⁻¹ • (z.2 - z.1 + ε • w)‖ < 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact hmul
  constructor
  · have hqrewrite : z.1 + (τ * gap) •
        (gap⁻¹ • (z.2 - z.1 + ε • w)) =
        (1 - τ) • z.1 + τ • (z.2 + ε • w) := by
      rw [smul_smul]
      have hmul : τ * gap * gap⁻¹ = τ := by field_simp [ne_of_gt hgap_pos]
      rw [hmul]
      module
    have hqNorm : ‖z.1 + (τ * gap) •
        (gap⁻¹ • (z.2 - z.1 + ε • w))‖ < 2 := by
      rw [hqrewrite]
      calc
        ‖(1 - τ) • z.1 + τ • (z.2 + ε • w)‖ ≤
            (1 - τ) * ‖z.1‖ + τ * ‖z.2 + ε • w‖ := by
              calc
                _ ≤ ‖(1 - τ) • z.1‖ + ‖τ • (z.2 + ε • w)‖ := norm_add_le _ _
                _ = _ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_nonneg (by linarith : 0 ≤ 1 - τ), abs_of_nonneg hτ₀]
        _ ≤ (1 - τ) * max ‖z.1‖ ‖z.2 + ε • w‖ +
              τ * max ‖z.1‖ ‖z.2 + ε • w‖ := by
                have hfirst := mul_le_mul_of_nonneg_left (le_max_left ‖z.1‖ ‖z.2 + ε • w‖)
                  (by linarith : 0 ≤ 1 - τ)
                have hsecond := mul_le_mul_of_nonneg_left (le_max_right ‖z.1‖ ‖z.2 + ε • w‖)
                  hτ₀
                linarith
        _ = max ‖z.1‖ ‖z.2 + ε • w‖ := by ring
        _ < 2 := max_lt (by linarith [hyNorm]) hxw
    simpa [hpiDriftBall, Metric.mem_ball, dist_eq_norm] using hqNorm
  · simpa [hpiDriftBall, Metric.mem_ball, dist_eq_norm] using hvel

private theorem hpiDriftSpatialLIntegral {d : ℕ} (ε gap τ : ℝ)
    (w : GKEK.Pos d) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1)
    (hw : w ∈ hpiDriftBall d 1) (hgap₁ : 1 ≤ gap) (hgap₃ : gap ≤ 3)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (H : GKEK.Pos d × GKEK.Pos d → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ y in hpiDriftBall d 1, ∫⁻ x in hpiDriftBall d 1,
      H (y + τ • (x - y + ε • w), gap⁻¹ • (x - y + ε • w)) ∂volume ∂volume) ≤
      ENNReal.ofReal (3 ^ Module.finrank ℝ (GKEK.Pos d)) *
        (∫⁻ q in hpiDriftBall d 2, ∫⁻ p in hpiDriftBall d 3,
          H (q, p) ∂volume ∂volume) := by
  let a : ℝ := gap⁻¹
  let b : ℝ := -gap⁻¹
  let c : GKEK.Pos d := gap⁻¹ • (ε • w)
  let k : ℝ := τ * gap
  let A : Set (GKEK.Pos d × GKEK.Pos d) :=
    hpiDriftBall d 1 ×ˢ hpiDriftBall d 1
  let B : Set (GKEK.Pos d × GKEK.Pos d) :=
    hpiDriftBall d 2 ×ˢ hpiDriftBall d 3
  let L : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d :=
    fun z => a • z.2 + b • z.1 + c
  let F : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d :=
    fun z => (z.1 + k • L z, L z)
  let F₀ : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d :=
    fun z => (z.1 + (τ * gap) • (gap⁻¹ • (z.2 - z.1 + ε • w)),
      gap⁻¹ • (z.2 - z.1 + ε • w))
  have hgap₀ : 0 < gap := by linarith
  have ha : a ≠ 0 := inv_ne_zero (ne_of_gt hgap₀)
  have hL (z : GKEK.Pos d × GKEK.Pos d) :
      L z = gap⁻¹ • (z.2 - z.1 + ε • w) := by
    dsimp [L, a, b, c]
    module
  have hF : F = F₀ := by
    funext z
    apply Prod.ext
    · dsimp [F, F₀, k]
      rw [hL]
    · exact hL z
  have hFpath (y x : GKEK.Pos d) :
      F (y, x) = (y + τ • (x - y + ε • w),
        gap⁻¹ • (x - y + ε • w)) := by
    calc
      F (y, x) = F₀ (y, x) := congrFun hF (y, x)
      _ = (y + τ • (x - y + ε • w), gap⁻¹ • (x - y + ε • w)) := by
        dsimp [F₀]
        rw [smul_smul]
        congr 1
        field_simp [ne_of_gt hgap₀]
  have hmaps₀ := hpiDriftSpatialMapsTo ε gap τ w hε₀ hε hw hgap₁ hτ₀ hτ₁
  have hmaps : Set.MapsTo F A B := by
    intro z hz
    have hz₀ : F₀ z ∈ B := by
      exact hmaps₀ hz
    simpa only [← hF] using hz₀
  have hAffine := hpi_setLIntegral_affinePair_le (E := GKEK.Pos d)
    (μ := volume) a b k c ha A B (fun z => H z) hmaps
  have hAffine' :
      (∫⁻ z in A, H (F z) ∂(volume.prod volume)) ≤
        ENNReal.ofReal |(a ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| *
          ∫⁻ z in B, H z ∂(volume.prod volume) := by
    simpa [F, L] using hAffine
  have hmeasF : Measurable F := by
    change Measurable (fun z : GKEK.Pos d × GKEK.Pos d =>
      (z.1 + k • (a • z.2 + b • z.1 + c), a • z.2 + b • z.1 + c))
    fun_prop
  have hFAE : AEMeasurable (fun z => H (F z)) ((volume.prod volume).restrict A) :=
    (hH.comp hmeasF).aemeasurable
  have hHAE : AEMeasurable H ((volume.prod volume).restrict B) := hH.aemeasurable
  have hJac : |(a ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| ≤
      (3 : ℝ) ^ Module.finrank ℝ (GKEK.Pos d) := by
    dsimp [a]
    rw [inv_pow, inv_inv, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by linarith) hgap₃ _
  have hJacENN : ENNReal.ofReal |(a ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| ≤
      ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ (GKEK.Pos d)) :=
    ENNReal.ofReal_le_ofReal hJac
  have hIntegral := hAffine'
  rw [MeasureTheory.setLIntegral_prod (f := fun z => H (F z)) hFAE] at hIntegral
  rw [MeasureTheory.setLIntegral_prod (f := H) hHAE] at hIntegral
  calc
    (∫⁻ y in hpiDriftBall d 1, ∫⁻ x in hpiDriftBall d 1,
      H (y + τ • (x - y + ε • w), gap⁻¹ • (x - y + ε • w)) ∂volume ∂volume) ≤
        ENNReal.ofReal |(a ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| *
          (∫⁻ q in hpiDriftBall d 2, ∫⁻ p in hpiDriftBall d 3,
            H (q, p) ∂volume ∂volume) := by
              simpa only [A, B, hFpath] using hIntegral
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ (GKEK.Pos d)) *
          (∫⁻ q in hpiDriftBall d 2, ∫⁻ p in hpiDriftBall d 3,
            H (q, p) ∂volume ∂volume) := by
              exact mul_le_mul_of_nonneg_right hJacENN (by positivity)

private theorem hpiDriftTimeMapsTo (η τ : ℝ) (hη : 0 < η)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    Set.MapsTo
      (fun z : ℝ × ℝ => (z.1 + τ * (z.2 - z.1), z.2 - z.1))
      (Set.Ioc (-3 : ℝ) (-2) ×ˢ Set.Ioc (-1 : ℝ) (-η))
      (Set.Ioo (-4 : ℝ) (-η / 2) ×ˢ Set.Ioo (1 : ℝ) 3) := by
  intro z hz
  rcases hz with ⟨hs, ht⟩
  simp only [Set.mem_Ioc] at hs ht
  change (-4 < z.1 + τ * (z.2 - z.1) ∧
      z.1 + τ * (z.2 - z.1) < -η / 2) ∧
    (1 < z.2 - z.1 ∧ z.2 - z.1 < 3)
  have hgap₁ : 1 < z.2 - z.1 := by linarith
  have hgap₃ : z.2 - z.1 < 3 := by linarith
  have hτgap : 0 ≤ τ * (z.2 - z.1) := mul_nonneg hτ₀ (by linarith)
  have hfactor : 0 ≤ (1 - τ) * (z.2 - z.1) :=
    mul_nonneg (by linarith) (by linarith)
  constructor
  · constructor
    · linarith
    · have hσ : z.1 + τ * (z.2 - z.1) =
          z.2 - (1 - τ) * (z.2 - z.1) := by ring
      rw [hσ]
      have hη₂ : -η < -η / 2 := by linarith
      linarith
  · exact ⟨hgap₁, hgap₃⟩

/-- Time-only change-of-variables estimate for helper the velocity drift step in the proof of the
kinetic Poincaré inequality with error, used in the velocity estimate. -/
theorem hpiDriftTimeLIntegral (η τ : ℝ) (hη : 0 < η)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ s in Set.Ioc (-3 : ℝ) (-2), ∫⁻ t in Set.Ioc (-1 : ℝ) (-η),
      H (s + τ * (t - s)) ∂volume ∂volume) ≤
      ENNReal.ofReal 2 *
        (∫⁻ σ in Set.Ioo (-4 : ℝ) (-η / 2), H σ ∂volume) := by
  let A : Set (ℝ × ℝ) := Set.Ioc (-3 : ℝ) (-2) ×ˢ Set.Ioc (-1 : ℝ) (-η)
  let B : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) (-η / 2) ×ˢ Set.Ioo (1 : ℝ) 3
  let F : ℝ × ℝ → ℝ × ℝ := fun z =>
    (z.1 + τ • (1 • z.2 + (-1) • z.1 + 0), 1 • z.2 + (-1) • z.1 + 0)
  let H' : ℝ × ℝ → ℝ≥0∞ := fun z => H z.1
  have hmaps : Set.MapsTo F A B := by
    intro z hz
    simpa [A, B, F, smul_eq_mul, sub_eq_add_neg, Set.mem_prod, Set.mem_Ioo] using
      hpiDriftTimeMapsTo η τ hη hτ₀ hτ₁ hz
  have hmapsAffine : Set.MapsTo
      (fun z : ℝ × ℝ =>
        (z.1 + τ • (fun z : ℝ × ℝ => (1 : ℝ) • z.2 + (-1 : ℝ) • z.1 + 0) z,
          (fun z : ℝ × ℝ => (1 : ℝ) • z.2 + (-1 : ℝ) • z.1 + 0) z)) A B := by
    simpa [F] using hmaps
  have hH' : Measurable H' := hH.comp measurable_fst
  have hAffine := hpi_setLIntegral_affinePair_le (E := ℝ) (μ := volume)
    (a := 1) (b := -1) (k := τ) (c := 0) (by norm_num) A B H' hmapsAffine
  have hAffine' :
      (∫⁻ z in A, H' (F z) ∂(volume.prod volume)) ≤
        ENNReal.ofReal |((1 : ℝ) ^ Module.finrank ℝ ℝ)⁻¹| *
          ∫⁻ z in B, H' z ∂(volume.prod volume) := by
    simpa [A, B, F, H', smul_eq_mul, sub_eq_add_neg] using hAffine
  have hmeasF : Measurable F := by
    change Measurable (fun z : ℝ × ℝ =>
      (z.1 + τ • (1 • z.2 + (-1) • z.1 + 0), 1 • z.2 + (-1) • z.1 + 0))
    fun_prop
  have hFAE : AEMeasurable (fun z => H' (F z))
      ((volume.prod volume).restrict A) := by
    exact (hH'.comp hmeasF).aemeasurable
  have hHAE : AEMeasurable H' ((volume.prod volume).restrict B) := hH'.aemeasurable
  have hIter := hAffine'
  rw [MeasureTheory.setLIntegral_prod (f := fun z => H' (F z)) hFAE] at hIter
  rw [MeasureTheory.setLIntegral_prod (f := H') hHAE] at hIter
  have hGapIntegral (σ : ℝ) :
      (∫⁻ r in Set.Ioo (1 : ℝ) 3, H σ ∂volume) = ENNReal.ofReal 2 * H σ := by
    rw [lintegral_const]
    norm_num [Real.volume_Ioo]
    exact mul_comm _ _
  have hFactor :
      (∫⁻ σ in Set.Ioo (-4 : ℝ) (-η / 2),
        ∫⁻ r in Set.Ioo (1 : ℝ) 3, H σ ∂volume ∂volume) =
        ENNReal.ofReal 2 *
          (∫⁻ σ in Set.Ioo (-4 : ℝ) (-η / 2), H σ ∂volume) := by
    calc
      _ = ∫⁻ σ in Set.Ioo (-4 : ℝ) (-η / 2), ENNReal.ofReal 2 * H σ ∂volume := by
        apply lintegral_congr
        intro σ
        exact hGapIntegral σ
      _ = _ := by rw [lintegral_const_mul _ hH]
  have hTimeBound :
      (∫⁻ s in Set.Ioc (-3 : ℝ) (-2), ∫⁻ t in Set.Ioc (-1 : ℝ) (-η),
        H (s + τ * (t - s)) ∂volume ∂volume) ≤
        ENNReal.ofReal 2 *
          (∫⁻ σ in Set.Ioo (-4 : ℝ) (-η / 2), H σ ∂volume) := by
    calc
      _ ≤ ENNReal.ofReal |((1 : ℝ) ^ Module.finrank ℝ ℝ)⁻¹| *
            (∫⁻ σ in Set.Ioo (-4 : ℝ) (-η / 2),
              ∫⁻ r in Set.Ioo (1 : ℝ) 3, H σ ∂volume ∂volume) := by
              simpa [A, B, F, H', smul_eq_mul, sub_eq_add_neg] using hIter
      _ = ENNReal.ofReal 2 *
            (∫⁻ σ in Set.Ioo (-4 : ℝ) (-η / 2), H σ ∂volume) := by
              rw [hFactor]
              simp
  exact hTimeBound

private theorem hpiDriftPairBoxExpansion {d : ℕ} (η : ℝ) (hη : 0 < η)
    (F : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ≥0∞)
    (hF : Measurable F) :
    let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
    let Qpast := GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)
    let T := Set.Ioc (-1 : ℝ) (-η)
    let S := Set.Ioc (-3 : ℝ) (-2)
    let B₁ := hpiDriftBall d 1
    (∫⁻ a, F a ∂((volume.restrict Q).prod (volume.restrict Qpast))) =
      ∫⁻ s in S, ∫⁻ y in B₁, ∫⁻ w in B₁, ∫⁻ t in T,
        ∫⁻ x in B₁, ∫⁻ v in B₁,
          F ((t, GKEK.Phase.mk x v), (s, GKEK.Phase.mk y w))
            ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
  dsimp only
  let Q : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)
  let T : Set ℝ := Set.Ioc (-1 : ℝ) (-η)
  let S : Set ℝ := Set.Ioc (-3 : ℝ) (-2)
  let B₁ : Set (GKEK.Pos d) := hpiDriftBall d 1
  let G : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z' =>
    ∫⁻ z in Q, F (z, z') ∂volume
  have hGmeas : Measurable G := by
    change Measurable (fun z' => ∫⁻ z, F (z, z') ∂(volume.restrict Q))
    have hswap : Measurable
        (Function.uncurry (fun z' z => F (z, z'))) := by
      change Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        F (p.2, p.1))
      exact hF.comp measurable_swap
    exact hswap.lintegral_prod_right
  have hInner (z' : ℝ × GKEK.Phase d) :
      (∫⁻ z in Q, F (z, z') ∂volume) =
        ∫⁻ t in T, ∫⁻ x in B₁, ∫⁻ v in B₁,
          F ((t, GKEK.Phase.mk x v), z') ∂volume ∂volume ∂volume := by
    dsimp [Q]
    rw [hpiDriftCylinderPresent η hη]
    exact hpi_lintegral_timePhase_box T B₁ B₁ (fun z => F (z, z'))
      (hF.comp (by fun_prop))
  have hOuter :
      (∫⁻ z' in Qpast, G z' ∂volume) =
        ∫⁻ s in S, ∫⁻ y in B₁, ∫⁻ w in B₁,
          G (s, GKEK.Phase.mk y w) ∂volume ∂volume ∂volume := by
    dsimp [Qpast]
    rw [hpiDriftCylinderPast]
    exact hpi_lintegral_timePhase_box S B₁ B₁ G hGmeas
  calc
    (∫⁻ a, F a ∂((volume.restrict Q).prod (volume.restrict Qpast))) =
        ∫⁻ z' in Qpast, ∫⁻ z in Q, F (z, z') ∂volume ∂volume := by
          rw [MeasureTheory.lintegral_prod_symm _ hF.aemeasurable]
    _ = ∫⁻ z' in Qpast, G z' ∂volume := rfl
    _ = ∫⁻ s in S, ∫⁻ y in B₁, ∫⁻ w in B₁,
          G (s, GKEK.Phase.mk y w) ∂volume ∂volume ∂volume := hOuter
    _ = ∫⁻ s in S, ∫⁻ y in B₁, ∫⁻ w in B₁, ∫⁻ t in T,
          ∫⁻ x in B₁, ∫⁻ v in B₁,
            F ((t, GKEK.Phase.mk x v), (s, GKEK.Phase.mk y w))
              ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro s
          apply lintegral_congr
          intro y
          apply lintegral_congr
          intro w
          exact hInner (s, GKEK.Phase.mk y w)

private theorem hpiDriftIntegralSwap {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (F : α × β → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, ∫⁻ y, F (x, y) ∂ν ∂μ) =
      ∫⁻ y, ∫⁻ x, F (x, y) ∂μ ∂ν :=
  MeasureTheory.lintegral_lintegral_swap hF.aemeasurable

private theorem hpiDriftReorderFive {d : ℕ} (S T : Set ℝ)
    (B : Set (GKEK.Pos d))
    (F : (ℝ × GKEK.Pos d) × (GKEK.Pos d × (ℝ × GKEK.Pos d)) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ s in S, ∫⁻ y in B, ∫⁻ w in B, ∫⁻ t in T, ∫⁻ x in B,
      F ((s, y), (w, (t, x))) ∂volume ∂volume ∂volume ∂volume ∂volume) =
    (∫⁻ s in S, ∫⁻ t in T, ∫⁻ w in B, ∫⁻ y in B, ∫⁻ x in B,
      F ((s, y), (w, (t, x))) ∂volume ∂volume ∂volume ∂volume ∂volume) := by
  let μB : Measure (GKEK.Pos d) := volume.restrict B
  let μT : Measure ℝ := volume.restrict T
  have hSwapWT (s : ℝ) (y : GKEK.Pos d) :
      (∫⁻ w, ∫⁻ t, ∫⁻ x,
        F ((s, y), (w, (t, x))) ∂μB ∂μT ∂μB) =
        ∫⁻ t, ∫⁻ w, ∫⁻ x,
          F ((s, y), (w, (t, x))) ∂μB ∂μB ∂μT := by
    let K : GKEK.Pos d × ℝ → ℝ≥0∞ := fun p =>
      ∫⁻ x, F ((s, y), (p.1, (p.2, x))) ∂μB
    have hK : Measurable K := by
      change Measurable (fun p : GKEK.Pos d × ℝ =>
        ∫⁻ x, F ((s, y), (p.1, (p.2, x))) ∂μB)
      have hJoint : Measurable (Function.uncurry
          (fun (p : GKEK.Pos d × ℝ) (x : GKEK.Pos d) =>
            F ((s, y), (p.1, (p.2, x))))) := by
        change Measurable (fun z : (GKEK.Pos d × ℝ) × GKEK.Pos d =>
          F ((s, y), (z.1.1, (z.1.2, z.2))))
        exact hF.comp (by fun_prop)
      exact hJoint.lintegral_prod_right
    change (∫⁻ w, ∫⁻ t, K (w, t) ∂μT ∂μB) =
      ∫⁻ t, ∫⁻ w, K (w, t) ∂μB ∂μT
    exact hpiDriftIntegralSwap μB μT K hK
  have hSwapYT (s : ℝ) :
      (∫⁻ y, ∫⁻ t, ∫⁻ w, ∫⁻ x,
        F ((s, y), (w, (t, x))) ∂μB ∂μB ∂μT ∂μB) =
        ∫⁻ t, ∫⁻ y, ∫⁻ w, ∫⁻ x,
          F ((s, y), (w, (t, x))) ∂μB ∂μB ∂μB ∂μT := by
    let L : GKEK.Pos d × ℝ → ℝ≥0∞ := fun p =>
      ∫⁻ w, ∫⁻ x, F ((s, p.1), (w, (p.2, x))) ∂μB ∂μB
    have hL : Measurable L := by
      change Measurable (fun p : GKEK.Pos d × ℝ => ∫⁻ w, ∫⁻ x,
        F ((s, p.1), (w, (p.2, x))) ∂μB ∂μB)
      have hInner : Measurable (Function.uncurry
          (fun (p : GKEK.Pos d × ℝ) (w : GKEK.Pos d) =>
            ∫⁻ x, F ((s, p.1), (w, (p.2, x))) ∂μB)) := by
        change Measurable (fun z : (GKEK.Pos d × ℝ) × GKEK.Pos d =>
          ∫⁻ x, F ((s, z.1.1), (z.2, (z.1.2, x))) ∂μB)
        have hInnerX : Measurable (Function.uncurry
            (fun (z : (GKEK.Pos d × ℝ) × GKEK.Pos d) (x : GKEK.Pos d) =>
              F ((s, z.1.1), (z.2, (z.1.2, x))))) := by
          change Measurable (fun z : ((GKEK.Pos d × ℝ) × GKEK.Pos d) × GKEK.Pos d =>
            F ((s, z.1.1.1), (z.1.2, (z.1.1.2, z.2))))
          exact hF.comp (by fun_prop)
        exact hInnerX.lintegral_prod_right
      exact hInner.lintegral_prod_right
    change (∫⁻ y, ∫⁻ t, L (y, t) ∂μT ∂μB) =
      ∫⁻ t, ∫⁻ y, L (y, t) ∂μB ∂μT
    exact hpiDriftIntegralSwap μB μT L hL
  have hSwapYW (s t : ℝ) :
      (∫⁻ y, ∫⁻ w, ∫⁻ x,
        F ((s, y), (w, (t, x))) ∂μB ∂μB ∂μB) =
        ∫⁻ w, ∫⁻ y, ∫⁻ x,
          F ((s, y), (w, (t, x))) ∂μB ∂μB ∂μB := by
    let M : GKEK.Pos d × GKEK.Pos d → ℝ≥0∞ := fun p =>
      ∫⁻ x, F ((s, p.1), (p.2, (t, x))) ∂μB
    have hM : Measurable M := by
      change Measurable (fun p : GKEK.Pos d × GKEK.Pos d =>
        ∫⁻ x, F ((s, p.1), (p.2, (t, x))) ∂μB)
      have hJoint : Measurable (Function.uncurry
          (fun (p : GKEK.Pos d × GKEK.Pos d) (x : GKEK.Pos d) =>
            F ((s, p.1), (p.2, (t, x))))) := by
        change Measurable (fun z : (GKEK.Pos d × GKEK.Pos d) × GKEK.Pos d =>
          F ((s, z.1.1), (z.1.2, (t, z.2))))
        exact hF.comp (by fun_prop)
      exact hJoint.lintegral_prod_right
    change (∫⁻ y, ∫⁻ w, M (y, w) ∂μB ∂μB) =
      ∫⁻ w, ∫⁻ y, M (y, w) ∂μB ∂μB
    exact hpiDriftIntegralSwap μB μB M hM
  calc
    _ = ∫⁻ s, ∫⁻ y, ∫⁻ w, ∫⁻ t, ∫⁻ x,
          F ((s, y), (w, (t, x))) ∂μB ∂μT ∂μB ∂μB ∂(volume.restrict S) := rfl
    _ = ∫⁻ s, ∫⁻ y, ∫⁻ t, ∫⁻ w, ∫⁻ x,
          F ((s, y), (w, (t, x))) ∂μB ∂μB ∂μT ∂μB ∂(volume.restrict S) := by
            apply lintegral_congr
            intro s
            apply lintegral_congr
            intro y
            exact hSwapWT s y
    _ = ∫⁻ s, ∫⁻ t, ∫⁻ y, ∫⁻ w, ∫⁻ x,
          F ((s, y), (w, (t, x))) ∂μB ∂μB ∂μB ∂μT ∂(volume.restrict S) := by
            apply lintegral_congr
            intro s
            exact hSwapYT s
    _ = ∫⁻ s, ∫⁻ t, ∫⁻ w, ∫⁻ y, ∫⁻ x,
          F ((s, y), (w, (t, x))) ∂μB ∂μB ∂μB ∂μT ∂(volume.restrict S) := by
            apply lintegral_congr
            intro s
            apply lintegral_congr
            intro t
            exact hSwapYW s t
    _ = _ := rfl

private theorem hpiDriftGammaRewrite {d : ℕ} (ε τ : ℝ)
    (z z' : ℝ × GKEK.Phase d) :
    (z'.1 + τ * (z.1 - z'.1),
      GKEK.Phase.mk (z'.2.q + τ • (z.2.q + ε • z'.2.p - z'.2.q))
        ((z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q))) =
    (z'.1 + τ * (z.1 - z'.1),
      GKEK.Phase.mk (z'.2.q + τ • (z.2.q - z'.2.q + ε • z'.2.p))
        ((z.1 - z'.1)⁻¹ • (z.2.q - z'.2.q + ε • z'.2.p))) := by
  have hD : z.2.q + ε • z'.2.p - z'.2.q =
      z.2.q - z'.2.q + ε • z'.2.p := by module
  apply Prod.ext
  · rfl
  · change WithLp.toLp 2
        (z'.2.q + τ • (z.2.q + ε • z'.2.p - z'.2.q),
          (z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q)) =
      WithLp.toLp 2
        (z'.2.q + τ • (z.2.q - z'.2.q + ε • z'.2.p),
          (z.1 - z'.1)⁻¹ • (z.2.q - z'.2.q + ε • z'.2.p))
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact congrArg (fun v => z'.2.q + τ • v) hD
    · exact congrArg (fun v => (z.1 - z'.1)⁻¹ • v) hD

set_option maxHeartbeats 400000 in
-- The restricted six-variable product-integral reduction exceeds the default heartbeat budget.
/-- The velocity drift step in the proof of the kinetic Poincaré inequality with error. The
fixed-parameter path map sends the restricted product of the present and past cylinders into a
common box with uniformly bounded density. -/
theorem hpi_lintegral_drift_path_le {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε η τ : ℝ), 0 < ε → ε ≤ 1 → 0 < η →
      τ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (H : ℝ × GKEK.Phase d → ℝ≥0∞), Measurable H →
        let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∩
          {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
        let Qpast := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (-2, GKEK.Phase.mk 0 0)
        let U' := {z : ℝ × GKEK.Phase d | -4 < z.1 ∧ z.1 < -η / 2 ∧
          ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
        let X := fun (z z' : ℝ × GKEK.Phase d) => z.2.q + ε • z'.2.p
        let W := fun (z z' : ℝ × GKEK.Phase d) =>
          (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
        (∫⁻ a, H (let z := a.1; let z' := a.2;
          (z'.1 + τ * (z.1 - z'.1), GKEK.Phase.mk
            (z'.2.q + τ • (X z z' - z'.2.q)) (W z z')))
          ∂((volume.restrict Q).prod (volume.restrict Qpast))) ≤
          ENNReal.ofReal C * ∫⁻ z in U', H z ∂volume := by
  classical
  let B₁ : Set (GKEK.Pos d) := hpiDriftBall d 1
  let B₂ : Set (GKEK.Pos d) := hpiDriftBall d 2
  let B₃ : Set (GKEK.Pos d) := hpiDriftBall d 3
  have hballCompact :
      (volume : Measure (GKEK.Pos d)) B₁ < ∞ := by
    calc
      (volume : Measure (GKEK.Pos d)) B₁ ≤
          volume (Metric.closedBall (0 : GKEK.Pos d) 1) :=
        measure_mono (Metric.ball_subset_closedBall)
      _ < ∞ := measure_closedBall_lt_top
  let m : ℝ := ((volume : Measure (GKEK.Pos d)) B₁).toReal
  let vMass : ℝ≥0∞ := (volume : Measure (GKEK.Pos d)) B₁
  let n : ℕ := Module.finrank ℝ (GKEK.Pos d)
  let C : ℝ := 2 * (3 : ℝ) ^ n * (1 + m) * (1 + m)
  have hm : 0 ≤ m := by positivity
  have hMassReal : vMass = ENNReal.ofReal m := by
    dsimp [vMass, m]
    exact (ENNReal.ofReal_toReal (ne_of_lt hballCompact)).symm
  have hOneMass : vMass ≤ ENNReal.ofReal (1 + m) := by
    rw [hMassReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hCpos : 0 < C := by positivity
  have hCfac : ENNReal.ofReal C =
      ENNReal.ofReal 2 * ENNReal.ofReal ((3 : ℝ) ^ n) *
        ENNReal.ofReal (1 + m) * ENNReal.ofReal (1 + m) := by
    dsimp [C]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
  have hCoeff : vMass * vMass * ENNReal.ofReal ((3 : ℝ) ^ n) * ENNReal.ofReal 2 ≤
      ENNReal.ofReal C := by
    rw [hMassReal, hCfac]
    have hm1 : ENNReal.ofReal m ≤ ENNReal.ofReal (1 + m) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    calc
      ENNReal.ofReal m * ENNReal.ofReal m * ENNReal.ofReal ((3 : ℝ) ^ n) *
          ENNReal.ofReal 2 =
            (ENNReal.ofReal m) ^ 2 * ENNReal.ofReal ((3 : ℝ) ^ n) * ENNReal.ofReal 2 := by
              simp [pow_two]
      _ ≤ ENNReal.ofReal (1 + m) * ENNReal.ofReal (1 + m) *
            ENNReal.ofReal ((3 : ℝ) ^ n) * ENNReal.ofReal 2 := by
              rw [← pow_two]
              gcongr
      _ = ENNReal.ofReal 2 * ENNReal.ofReal ((3 : ℝ) ^ n) *
            ENNReal.ofReal (1 + m) * ENNReal.ofReal (1 + m) := by ac_rfl
      _ = _ := rfl
  refine ⟨C, hCpos, ?_⟩
  intro ε η τ hε hε₁ hη hτ H hH
  let Q : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)
  let T : Set ℝ := Set.Ioc (-1 : ℝ) (-η)
  let S : Set ℝ := Set.Ioc (-3 : ℝ) (-2)
  let T₀ : Set ℝ := Set.Ioo (-4 : ℝ) (-η / 2)
  let U' : Set (ℝ × GKEK.Phase d) :=
    {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
  let X : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → GKEK.Pos d :=
    fun z z' => z.2.q + ε • z'.2.p
  let W : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → GKEK.Pos d :=
    fun z z' => (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
  let γ : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) →
      ℝ × GKEK.Phase d := fun a =>
    let z := a.1
    let z' := a.2
    (z'.1 + τ * (z.1 - z'.1),
      GKEK.Phase.mk (z'.2.q + τ • (X z z' - z'.2.q)) (W z z'))
  let γ₀ : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) →
      ℝ × GKEK.Phase d := fun a =>
    (a.2.1 + τ * (a.1.1 - a.2.1),
      GKEK.Phase.mk
        (a.2.2.q + τ • (a.1.2.q - a.2.2.q + ε • a.2.2.p))
        ((a.1.1 - a.2.1)⁻¹ • (a.1.2.q - a.2.2.q + ε • a.2.2.p)))
  have hγEq (a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) :
      γ a = γ₀ a := by
    dsimp [γ, γ₀, X, W]
    exact hpiDriftGammaRewrite ε τ a.1 a.2
  have hτ₀ : 0 ≤ τ := hτ.1
  have hτ₁ : τ ≤ 1 := hτ.2
  let Fpair : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ≥0∞ :=
    fun a => H (γ₀ a)
  have hγ₀meas : Measurable γ₀ := by
    have hq1 : Continuous (fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        a.1.2.q) := hpiDriftContinuousPhaseQ.comp continuous_fst
    have hq2 : Continuous (fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        a.2.2.q) := hpiDriftContinuousPhaseQ.comp continuous_snd
    have hp2 : Continuous (fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        a.2.2.p) := hpiDriftContinuousPhaseP.comp continuous_snd
    have hbase : Continuous (fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        a.1.2.q - a.2.2.q + ε • a.2.2.p) :=
      (hq1.sub hq2).add
        ((continuous_const : Continuous (fun _ : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => ε)).smul hp2)
    have hq : Continuous (fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        a.2.2.q + τ • (a.1.2.q - a.2.2.q + ε • a.2.2.p)) :=
      hq2.add ((continuous_const : Continuous (fun _ : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => τ)).smul hbase)
    have hgap : Measurable (fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        a.1.1 - a.2.1) := by fun_prop
    have hp : Measurable (fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        (a.1.1 - a.2.1)⁻¹ • (a.1.2.q - a.2.2.q + ε • a.2.2.p)) := by fun_prop
    have hphase := hpiDriftContinuousPhaseMk.measurable.comp (hq.measurable.prodMk hp)
    have ht : Measurable (fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        a.2.1 + τ * (a.1.1 - a.2.1)) := by fun_prop
    change Measurable (fun a : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      (a.2.1 + τ * (a.1.1 - a.2.1), GKEK.Phase.mk
        (a.2.2.q + τ • (a.1.2.q - a.2.2.q + ε • a.2.2.p))
        ((a.1.1 - a.2.1)⁻¹ • (a.1.2.q - a.2.2.q + ε • a.2.2.p))))
    exact ht.prodMk hphase
  have hFpair : Measurable Fpair := hH.comp hγ₀meas
  have hSourceReplace :
      (∫⁻ a, H (γ a) ∂((volume.restrict Q).prod (volume.restrict Qpast))) =
        ∫⁻ a, Fpair a ∂((volume.restrict Q).prod (volume.restrict Qpast)) := by
    apply lintegral_congr
    intro a
    exact congrArg H (hγEq a)
  have hExpand := hpiDriftPairBoxExpansion (d := d) η hη Fpair hFpair
  have hConstV (s : ℝ) (y w : GKEK.Pos d) (t : ℝ) (x : GKEK.Pos d) :
      (∫⁻ v in B₁, Fpair ((t, GKEK.Phase.mk x v),
          (s, GKEK.Phase.mk y w)) ∂volume) =
        vMass * H (s + τ * (t - s),
          GKEK.Phase.mk
            (y + τ • (x - y + ε • w))
            ((t - s)⁻¹ • (x - y + ε • w))) := by
    calc
      _ = ∫⁻ v in B₁, Fpair ((t, GKEK.Phase.mk x 0),
            (s, GKEK.Phase.mk y w)) ∂volume := by
              apply lintegral_congr
              intro v
              simp [Fpair, γ₀, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      _ = vMass * Fpair ((t, GKEK.Phase.mk x 0),
            (s, GKEK.Phase.mk y w)) := by
              rw [lintegral_const]
              simp [vMass, mul_comm]
      _ = _ := by
            simp only [Fpair]
            apply congrArg (fun z : ℝ × GKEK.Phase d => vMass * H z)
            rfl
  let F₅ : (ℝ × GKEK.Pos d) × (GKEK.Pos d × (ℝ × GKEK.Pos d)) → ℝ≥0∞ :=
    fun a => vMass * H
      (a.1.1 + τ * (a.2.2.1 - a.1.1),
        GKEK.Phase.mk
          (a.1.2 + τ • (a.2.2.2 - a.1.2 + ε • a.2.1))
          ((a.2.2.1 - a.1.1)⁻¹ • (a.2.2.2 - a.1.2 + ε • a.2.1)))
  have hF₅meas : Measurable F₅ := by
    have hq : Continuous (fun a : (ℝ × GKEK.Pos d) ×
        (GKEK.Pos d × (ℝ × GKEK.Pos d)) =>
        a.1.2 + τ • (a.2.2.2 - a.1.2 + ε • a.2.1)) := by fun_prop
    have hp : Measurable (fun a : (ℝ × GKEK.Pos d) ×
        (GKEK.Pos d × (ℝ × GKEK.Pos d)) =>
        (a.2.2.1 - a.1.1)⁻¹ • (a.2.2.2 - a.1.2 + ε • a.2.1)) := by fun_prop
    have hphase := hpiDriftContinuousPhaseMk.measurable.comp (hq.measurable.prodMk hp)
    have ht : Continuous (fun a : (ℝ × GKEK.Pos d) ×
        (GKEK.Pos d × (ℝ × GKEK.Pos d)) =>
        a.1.1 + τ * (a.2.2.1 - a.1.1)) := by fun_prop
    exact (hH.comp (ht.measurable.prodMk hphase)).const_mul vMass
  have hAfterV :
      (∫⁻ s in S, ∫⁻ y in B₁, ∫⁻ w in B₁, ∫⁻ t in T, ∫⁻ x in B₁,
        ∫⁻ v in B₁, Fpair ((t, GKEK.Phase.mk x v),
          (s, GKEK.Phase.mk y w)) ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume) =
      ∫⁻ s in S, ∫⁻ y in B₁, ∫⁻ w in B₁, ∫⁻ t in T, ∫⁻ x in B₁,
        F₅ ((s, y), (w, (t, x))) ∂volume ∂volume ∂volume ∂volume ∂volume := by
    apply lintegral_congr
    intro s
    apply lintegral_congr
    intro y
    apply lintegral_congr
    intro w
    apply lintegral_congr
    intro t
    apply lintegral_congr
    intro x
    simpa [F₅] using hConstV s y w t x
  have hReordered :
      (∫⁻ a, Fpair a ∂((volume.restrict Q).prod (volume.restrict Qpast))) =
        ∫⁻ s in S, ∫⁻ t in T, ∫⁻ w in B₁, ∫⁻ y in B₁, ∫⁻ x in B₁,
          F₅ ((s, y), (w, (t, x))) ∂volume ∂volume ∂volume ∂volume ∂volume := by
    calc
      _ = ∫⁻ s in S, ∫⁻ y in B₁, ∫⁻ w in B₁, ∫⁻ t in T,
            ∫⁻ x in B₁, ∫⁻ v in B₁,
              Fpair ((t, GKEK.Phase.mk x v), (s, GKEK.Phase.mk y w))
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
                  simpa [Q, Qpast, T, S, B₁] using hExpand
      _ = ∫⁻ s in S, ∫⁻ y in B₁, ∫⁻ w in B₁, ∫⁻ t in T,
            ∫⁻ x in B₁, F₅ ((s, y), (w, (t, x)))
              ∂volume ∂volume ∂volume ∂volume ∂volume := hAfterV
      _ = ∫⁻ s in S, ∫⁻ t in T, ∫⁻ w in B₁, ∫⁻ y in B₁, ∫⁻ x in B₁,
            F₅ ((s, y), (w, (t, x))) ∂volume ∂volume ∂volume ∂volume ∂volume :=
              hpiDriftReorderFive S T B₁ F₅ hF₅meas
  let Hbox : ℝ → ℝ≥0∞ := fun σ =>
    ∫⁻ q in B₂, ∫⁻ p in B₃, H (σ, GKEK.Phase.mk q p) ∂volume ∂volume
  have hHboxMeas : Measurable Hbox := by
    change Measurable (fun σ => ∫⁻ q in B₂, ∫⁻ p in B₃,
      H (σ, GKEK.Phase.mk q p) ∂volume ∂volume)
    have hInner : Measurable (Function.uncurry
        (fun (z : ℝ × GKEK.Pos d) (p : GKEK.Pos d) =>
          H (z.1, GKEK.Phase.mk z.2 p))) := by
      change Measurable (fun z : (ℝ × GKEK.Pos d) × GKEK.Pos d =>
        H (z.1.1, GKEK.Phase.mk z.1.2 z.2))
      have hq : Measurable (fun z : (ℝ × GKEK.Pos d) × GKEK.Pos d => z.1.2) := by
        fun_prop
      have hp : Measurable (fun z : (ℝ × GKEK.Pos d) × GKEK.Pos d => z.2) := by
        fun_prop
      have ht : Measurable (fun z : (ℝ × GKEK.Pos d) × GKEK.Pos d => z.1.1) := by
        fun_prop
      exact hH.comp (ht.prodMk
        (hpiDriftContinuousPhaseMk.measurable.comp (hq.prodMk hp)))
    have hInnerIntegral : Measurable (fun z : ℝ × GKEK.Pos d =>
        ∫⁻ p in B₃, H (z.1, GKEK.Phase.mk z.2 p) ∂volume) := by
      exact hInner.lintegral_prod_right
    have hOuter : Measurable (Function.uncurry
        (fun σ q => ∫⁻ p in B₃, H (σ, GKEK.Phase.mk q p) ∂volume)) := by
      change Measurable (fun z : ℝ × GKEK.Pos d =>
        ∫⁻ p in B₃, H (z.1, GKEK.Phase.mk z.2 p) ∂volume)
      exact hInnerIntegral
    change Measurable (fun σ =>
      ∫⁻ q, (fun σ q => ∫⁻ p in B₃,
        H (σ, GKEK.Phase.mk q p) ∂volume) σ q ∂(volume.restrict B₂))
    exact hOuter.lintegral_prod_right
  have hJointTime : Measurable (Function.uncurry
      (fun s t => Hbox (s + τ * (t - s)))) := by
    change Measurable (fun z : ℝ × ℝ => Hbox (z.1 + τ * (z.2 - z.1)))
    exact hHboxMeas.comp (by fun_prop)
  have hTimeInnerMeas (s : ℝ) :
      Measurable (fun t => Hbox (s + τ * (t - s))) := by
    exact hHboxMeas.comp (by fun_prop)
  have hTimeOuterMeas : Measurable (fun s =>
      ∫⁻ t in T, Hbox (s + τ * (t - s)) ∂volume) := by
    exact hJointTime.lintegral_prod_right
  let cSpatial : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ n)
  have hInnerBound (s t : ℝ) (w : GKEK.Pos d)
      (hs : s ∈ S) (ht : t ∈ T) (hw : w ∈ B₁) :
      (∫⁻ y in B₁, ∫⁻ x in B₁,
        F₅ ((s, y), (w, (t, x))) ∂volume ∂volume) ≤
        vMass * (cSpatial * Hbox (s + τ * (t - s))) := by
    have hs' : -3 < s ∧ s ≤ -2 := by
      change s ∈ Set.Ioc (-3 : ℝ) (-2) at hs
      exact hs
    have ht' : -1 < t ∧ t ≤ -η := by
      change t ∈ Set.Ioc (-1 : ℝ) (-η) at ht
      exact ht
    have hgap₁ : 1 ≤ t - s := by linarith
    have hgap₃ : t - s ≤ 3 := by
      have htneg : t < 0 := by linarith
      linarith
    let Hst : GKEK.Pos d × GKEK.Pos d → ℝ≥0∞ := fun p =>
      H (s + τ * (t - s), GKEK.Phase.mk p.1 p.2)
    have hHst : Measurable Hst := by
      change Measurable (fun p : GKEK.Pos d × GKEK.Pos d =>
        H (s + τ * (t - s), GKEK.Phase.mk p.1 p.2))
      exact hH.comp (measurable_const.prodMk hpiDriftContinuousPhaseMk.measurable)
    let Kxy : GKEK.Pos d × GKEK.Pos d → ℝ≥0∞ := fun p =>
      Hst (p.1 + τ • (p.2 - p.1 + ε • w),
        (t - s)⁻¹ • (p.2 - p.1 + ε • w))
    have hKxy : Measurable Kxy := by
      change Measurable (fun p : GKEK.Pos d × GKEK.Pos d =>
        Hst (p.1 + τ • (p.2 - p.1 + ε • w),
          (t - s)⁻¹ • (p.2 - p.1 + ε • w)))
      exact hHst.comp (by fun_prop)
    have hXMeas (y : GKEK.Pos d) : Measurable (fun x => Kxy (y, x)) :=
      hKxy.comp (by fun_prop)
    have hYMeas : Measurable (fun y => ∫⁻ x in B₁, Kxy (y, x) ∂volume) := by
      have hJoint : Measurable (Function.uncurry
          (fun (y : GKEK.Pos d) (x : GKEK.Pos d) => Kxy (y, x))) := by
        change Measurable (fun p : GKEK.Pos d × GKEK.Pos d => Kxy p)
        exact hKxy
      exact hJoint.lintegral_prod_right
    have hSpatial := hpiDriftSpatialLIntegral ε (t - s) τ w hε.le hε₁ hw
      hgap₁ hgap₃ hτ₀ hτ₁ Hst hHst
    calc
      (∫⁻ y in B₁, ∫⁻ x in B₁,
        F₅ ((s, y), (w, (t, x))) ∂volume ∂volume) =
          vMass * (∫⁻ y in B₁, ∫⁻ x in B₁, Kxy (y, x) ∂volume ∂volume) := by
            calc
              _ = ∫⁻ y in B₁, ∫⁻ x in B₁, vMass * Kxy (y, x) ∂volume ∂volume := by
                    apply lintegral_congr
                    intro y
                    apply lintegral_congr
                    intro x
                    simp [F₅, Kxy, Hst]
              _ = ∫⁻ y in B₁, vMass * (∫⁻ x in B₁, Kxy (y, x) ∂volume) ∂volume := by
                    apply lintegral_congr
                    intro y
                    rw [lintegral_const_mul _ (hXMeas y)]
              _ = _ := by rw [lintegral_const_mul _ hYMeas]
      _ ≤ vMass * (cSpatial * Hbox (s + τ * (t - s))) := by
            exact mul_le_mul_of_nonneg_left hSpatial (by positivity)
  have hSpatialAll :
      (∫⁻ s in S, ∫⁻ t in T, ∫⁻ w in B₁, ∫⁻ y in B₁, ∫⁻ x in B₁,
        F₅ ((s, y), (w, (t, x))) ∂volume ∂volume ∂volume ∂volume ∂volume) ≤
      ∫⁻ s in S, ∫⁻ t in T, ∫⁻ w in B₁,
        vMass * (cSpatial * Hbox (s + τ * (t - s))) ∂volume ∂volume ∂volume := by
    apply lintegral_mono_ae
    have hSmeas : MeasurableSet S := by simp [S, measurableSet_Ioc]
    filter_upwards [ae_restrict_mem hSmeas] with s hs
    apply lintegral_mono_ae
    have hTmeas : MeasurableSet T := by simp [T, measurableSet_Ioc]
    filter_upwards [ae_restrict_mem hTmeas] with t ht
    apply lintegral_mono_ae
    have hBmeas : MeasurableSet B₁ := by
      exact Metric.isOpen_ball.measurableSet
    filter_upwards [ae_restrict_mem hBmeas] with w hw
    exact hInnerBound s t w hs ht hw
  have hAfterW :
      (∫⁻ s in S, ∫⁻ t in T, ∫⁻ w in B₁,
        vMass * (cSpatial * Hbox (s + τ * (t - s))) ∂volume ∂volume ∂volume) =
        vMass * vMass * cSpatial *
          (∫⁻ s in S, ∫⁻ t in T, Hbox (s + τ * (t - s)) ∂volume ∂volume) := by
    calc
      _ = ∫⁻ s in S, ∫⁻ t in T,
            (vMass * (cSpatial * Hbox (s + τ * (t - s)))) * vMass
              ∂volume ∂volume := by
                apply lintegral_congr
                intro s
                apply lintegral_congr
                intro t
                simp [lintegral_const, vMass, mul_assoc, mul_comm, mul_left_comm]
      _ = ∫⁻ s in S, ((vMass * cSpatial) * vMass) *
            (∫⁻ t in T, Hbox (s + τ * (t - s)) ∂volume) ∂volume := by
                apply lintegral_congr
                intro s
                have hpoint (t : ℝ) :
                    (vMass * (cSpatial * Hbox (s + τ * (t - s)))) * vMass =
                      ((vMass * cSpatial) * vMass) * Hbox (s + τ * (t - s)) := by
                  ac_rfl
                calc
                  _ = ∫⁻ t in T, ((vMass * cSpatial) * vMass) *
                        Hbox (s + τ * (t - s)) ∂volume := by
                          apply lintegral_congr
                          intro t
                          exact hpoint t
                  _ = _ := by rw [lintegral_const_mul _ (hTimeInnerMeas s)]
      _ = vMass * vMass * cSpatial *
            (∫⁻ s in S, ∫⁻ t in T, Hbox (s + τ * (t - s)) ∂volume ∂volume) := by
                rw [lintegral_const_mul _ hTimeOuterMeas]
                ac_rfl
  have hTimeBound := hpiDriftTimeLIntegral η τ hη hτ₀ hτ₁ Hbox hHboxMeas
  have hOutputBox :
      (∫⁻ σ in T₀, Hbox σ ∂volume) =
        ∫⁻ z in {z : ℝ × GKEK.Phase d | z.1 ∈ T₀ ∧
          z.2.q ∈ B₂ ∧ z.2.p ∈ B₃}, H z ∂volume := by
    simpa [Hbox, B₂, B₃] using
      (hpi_lintegral_timePhase_box T₀ B₂ B₃ H hH).symm
  have hBoxSubset :
      {z : ℝ × GKEK.Phase d | z.1 ∈ T₀ ∧ z.2.q ∈ B₂ ∧ z.2.p ∈ B₃} ⊆ U' := by
    intro z hz
    rcases hz with ⟨ht, hq, hp⟩
    have ht' : -4 < z.1 ∧ z.1 < -η / 2 := by
      simpa [T₀, Set.mem_Ioo] using ht
    have hq' : ‖z.2.q‖ < 2 := by
      simpa [B₂, hpiDriftBall, Metric.mem_ball, dist_eq_norm] using hq
    have hp' : ‖z.2.p‖ < 3 := by
      simpa [B₃, hpiDriftBall, Metric.mem_ball, dist_eq_norm] using hp
    exact ⟨ht'.1, ht'.2, by linarith, by linarith⟩
  have hBoxLe : (∫⁻ σ in T₀, Hbox σ ∂volume) ≤ ∫⁻ z in U', H z ∂volume := by
    calc
      _ = ∫⁻ z in {z : ℝ × GKEK.Phase d | z.1 ∈ T₀ ∧
          z.2.q ∈ B₂ ∧ z.2.p ∈ B₃}, H z ∂volume := hOutputBox
      _ ≤ ∫⁻ z in U', H z ∂volume := lintegral_mono_set hBoxSubset
  calc
    (∫⁻ a, H (γ a) ∂((volume.restrict Q).prod (volume.restrict Qpast))) =
        ∫⁻ a, Fpair a ∂((volume.restrict Q).prod (volume.restrict Qpast)) := hSourceReplace
    _ = ∫⁻ s in S, ∫⁻ t in T, ∫⁻ w in B₁, ∫⁻ y in B₁, ∫⁻ x in B₁,
          F₅ ((s, y), (w, (t, x))) ∂volume ∂volume ∂volume ∂volume ∂volume := hReordered
    _ ≤ ∫⁻ s in S, ∫⁻ t in T, ∫⁻ w in B₁,
          vMass * (cSpatial * Hbox (s + τ * (t - s)))
            ∂volume ∂volume ∂volume := hSpatialAll
    _ = vMass * vMass * cSpatial *
          (∫⁻ s in S, ∫⁻ t in T, Hbox (s + τ * (t - s)) ∂volume ∂volume) := hAfterW
    _ ≤ vMass * vMass * cSpatial * (ENNReal.ofReal 2 * ∫⁻ σ in T₀, Hbox σ ∂volume) := by
          exact mul_le_mul_of_nonneg_left hTimeBound (by positivity)
    _ ≤ ENNReal.ofReal C * ∫⁻ z in U', H z ∂volume := by
          have hcoef : vMass * vMass * cSpatial * ENNReal.ofReal 2 ≤ ENNReal.ofReal C := by
            simpa [cSpatial, mul_assoc, mul_comm, mul_left_comm] using hCoeff
          calc
            _ = (vMass * vMass * cSpatial * ENNReal.ofReal 2) *
                  (∫⁻ σ in T₀, Hbox σ ∂volume) := by ac_rfl
            _ ≤ ENNReal.ofReal C * (∫⁻ σ in T₀, Hbox σ ∂volume) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ ≤ ENNReal.ofReal C * ∫⁻ z in U', H z ∂volume := by
                gcongr

end

end GKEK.Internal.Regularity

end
