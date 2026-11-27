/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.gibbs
import GeometricKineticEK.Frozen.Defs.Phase_mk
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Truncated Gaussian momentum mass
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped Pointwise

namespace GKEK.Internal.Wells

private theorem phase_q_continuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.q) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
    (WithLp.ofLp x).1)
  fun_prop

private theorem phase_p_continuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.p) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
    (WithLp.ofLp x).2)
  fun_prop

private theorem ham_continuous_of_locallyLipschitz {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) : Continuous (GKEK.ham U) := by
  change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact Continuous.add (hU_lip.continuous.comp phase_q_continuous)
    (Continuous.div_const ((continuous_norm.comp phase_p_continuous).pow 2) 2)

private theorem phase_ball_product_measurable {d : ℕ} (q₀ : GKEK.Pos d) (r : ℝ) :
    MeasurableSet {x : GKEK.Phase d |
      x.q ∈ Metric.ball q₀ r ∧ x.p ∈ Metric.ball (0 : GKEK.Pos d) r} := by
  exact (measurableSet_ball.preimage phase_q_continuous.measurable).inter
    (measurableSet_ball.preimage phase_p_continuous.measurable)

private theorem gibbs_set_integral_one_eq_density {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (ε : ℝ) (D : Set (GKEK.Phase d))
    (hD : MeasurableSet D) :
    (∫ _x in D, (1 : ℝ) ∂GKEK.gibbs U ε) =
      ∫ x in D, Real.exp (-GKEK.ham U x / ε) ∂volume := by
  have hham : Continuous (GKEK.ham U) := ham_continuous_of_locallyLipschitz U hU_lip
  have hf : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) := by
    fun_prop
  have htop : ∀ᵐ x ∂(volume.restrict D),
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) < ⊤ := by
    filter_upwards [] with _
    exact ENNReal.ofReal_lt_top
  rw [GKEK.gibbs, setIntegral_withDensity_eq_setIntegral_toReal_smul hf htop
    (fun _ : GKEK.Phase d => (1 : ℝ)) hD]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_one]

private theorem gaussian_half_integrable {d : ℕ} :
    Integrable (fun p : GKEK.Pos d => Real.exp (-‖p‖ ^ 2 / 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [show (∫ p : GKEK.Pos d, Real.exp (-‖p‖ ^ 2 / 2) ∂volume) =
      ∫ p : GKEK.Pos d, Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2) ∂volume from ?_]
  · rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V := GKEK.Pos d)
      (by norm_num : 0 < (1 / 2 : ℝ))]
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  · apply integral_congr_ae
    exact ae_of_all _ fun p => by ring_nf

private theorem gaussian_half_integral {d : ℕ} :
    (∫ p : GKEK.Pos d, Real.exp (-‖p‖ ^ 2 / 2) ∂volume) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) := by
  calc
    (∫ p : GKEK.Pos d, Real.exp (-‖p‖ ^ 2 / 2) ∂volume) =
        ∫ p : GKEK.Pos d, Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2) ∂volume := by
          apply integral_congr_ae
          exact ae_of_all _ fun p => by ring_nf
    _ = (Real.pi / (1 / 2 : ℝ)) ^
          ((Module.finrank ℝ (GKEK.Pos d) : ℝ) / 2) :=
        GaussianFourier.integral_rexp_neg_mul_sq_norm (V := GKEK.Pos d)
          (by norm_num : 0 < (1 / 2 : ℝ))
    _ = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
          rw [finrank_euclideanSpace_fin]
          congr 1
          field_simp

private theorem gaussian_ball_integral_tendsto {d : ℕ} :
    Tendsto (fun R : ℝ =>
      ∫ p in Metric.ball (0 : GKEK.Pos d) R,
        Real.exp (-‖p‖ ^ 2 / 2) ∂volume) atTop
      (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2))) := by
  let g : GKEK.Pos d → ℝ := fun p => Real.exp (-‖p‖ ^ 2 / 2)
  let F : ℝ → GKEK.Pos d → ℝ := fun R =>
    (Metric.ball (0 : GKEK.Pos d) R).indicator g
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hF_meas : ∀ R : ℝ, AEStronglyMeasurable (F R) volume := by
    intro R
    have hmeas : Measurable (F R) := by
      dsimp [F]
      exact hg.measurable.indicator measurableSet_ball
    exact hmeas.aestronglyMeasurable
  have hbound : ∀ᶠ R : ℝ in atTop,
      ∀ᵐ p ∂volume, ‖F R p‖ ≤ g p := by
    filter_upwards [] with R
    exact ae_of_all _ fun p => by
      by_cases hp : p ∈ Metric.ball (0 : GKEK.Pos d) R
      · simp [F, hp, g, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      · simp [F, hp, g, Real.exp_nonneg]
  have hpoint (p : GKEK.Pos d) :
      Tendsto (fun R : ℝ => F R p) atTop (𝓝 (g p)) := by
    have hmem : ∀ᶠ R : ℝ in atTop, p ∈ Metric.ball (0 : GKEK.Pos d) R := by
      filter_upwards [eventually_ge_atTop (‖p‖ + 1)] with R hR
      simpa [Metric.mem_ball, dist_eq_norm] using
        (lt_of_lt_of_le (by linarith : ‖p‖ < ‖p‖ + 1) hR)
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [hmem] with R hR
    simp [F, hR]
  have hlim : ∀ᵐ p ∂volume, Tendsto (fun R : ℝ => F R p) atTop (𝓝 (g p)) :=
    ae_of_all _ hpoint
  have hconv := tendsto_integral_filter_of_dominated_convergence g
    (Filter.Eventually.of_forall hF_meas) hbound gaussian_half_integrable hlim
  have hEq (R : ℝ) :
      (∫ p, F R p ∂volume) =
        ∫ p in Metric.ball (0 : GKEK.Pos d) R,
          Real.exp (-‖p‖ ^ 2 / 2) ∂volume := by
    dsimp [F, g]
    exact integral_indicator measurableSet_ball
  have hconv' : Tendsto (fun R : ℝ =>
      ∫ p in Metric.ball (0 : GKEK.Pos d) R,
        Real.exp (-‖p‖ ^ 2 / 2) ∂volume) atTop
      (𝓝 (∫ p, g p ∂volume)) := by
    apply hconv.congr'
    filter_upwards [] with R
    exact hEq R
  simpa [gaussian_half_integral, g] using hconv'

private theorem sqrt_pow_eq_rpow {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (Real.sqrt ε) ^ d = ε ^ ((d : ℝ) / 2) := by
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
  congr 1
  ring

private theorem truncated_gaussian_scale {d : ℕ} {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) :
    (∫ p in Metric.ball (0 : GKEK.Pos d) r,
      Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume) =
      (Real.sqrt ε) ^ d *
        ∫ p in Metric.ball (0 : GKEK.Pos d) (r / Real.sqrt ε),
          Real.exp (-‖p‖ ^ 2 / 2) ∂volume := by
  let R : ℝ := Real.sqrt ε
  have hR : 0 < R := Real.sqrt_pos.2 hε
  have hR2 : R ^ 2 = ε := Real.sq_sqrt hε.le
  have hball : R • Metric.ball (0 : GKEK.Pos d) (r / R) =
      Metric.ball (0 : GKEK.Pos d) r := by
    rw [← Set.image_smul]
    rw [Metric.smul_image_ball hR.ne' (0 : GKEK.Pos d) (r / R)]
    simp only [smul_zero, Real.norm_of_nonneg hR.le]
    congr 1
    field_simp [hR.ne']
  have hchange := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun p : GKEK.Pos d => Real.exp (-‖p‖ ^ 2 / (2 * ε)))
    (Metric.ball (0 : GKEK.Pos d) (r / R)) hR
  rw [hball] at hchange
  have hleft (p : GKEK.Pos d) :
      Real.exp (-‖R • p‖ ^ 2 / (2 * ε)) = Real.exp (-‖p‖ ^ 2 / 2) := by
    congr 1
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_pow, hR2]
    field_simp [hε.ne']
  have hscaled :
      (∫ p in Metric.ball (0 : GKEK.Pos d) (r / R),
        Real.exp (-‖p‖ ^ 2 / 2) ∂volume) =
        (R ^ d)⁻¹ *
          ∫ p in Metric.ball (0 : GKEK.Pos d) r,
            Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume := by
    calc
      _ = ∫ p in Metric.ball (0 : GKEK.Pos d) (r / R),
            Real.exp (-‖R • p‖ ^ 2 / (2 * ε)) ∂volume := by
              apply integral_congr_ae
              exact ae_of_all _ fun p => (hleft p).symm
      _ = _ := by
            simpa [finrank_euclideanSpace_fin, smul_eq_mul] using hchange
  have hRpow : 0 < R ^ d := pow_pos hR d
  calc
    (∫ p in Metric.ball (0 : GKEK.Pos d) r,
      Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume) =
        R ^ d * ((R ^ d)⁻¹ *
          ∫ p in Metric.ball (0 : GKEK.Pos d) r,
            Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume) := by
              field_simp [hRpow.ne']
    _ = R ^ d *
          ∫ p in Metric.ball (0 : GKEK.Pos d) (r / R),
            Real.exp (-‖p‖ ^ 2 / 2) ∂volume := by rw [← hscaled]
    _ = (Real.sqrt ε) ^ d *
          ∫ p in Metric.ball (0 : GKEK.Pos d) (r / Real.sqrt ε),
            Real.exp (-‖p‖ ^ 2 / 2) ∂volume := by rfl

private theorem truncated_gaussian_normalized_scale {d : ℕ} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    ((∫ p in Metric.ball (0 : GKEK.Pos d) r,
      Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume) /
        (2 * Real.pi * ε) ^ ((d : ℝ) / 2)) =
      ((∫ p in Metric.ball (0 : GKEK.Pos d) (r / Real.sqrt ε),
        Real.exp (-‖p‖ ^ 2 / 2) ∂volume) /
          (2 * Real.pi) ^ ((d : ℝ) / 2)) := by
  rw [truncated_gaussian_scale hr hε, sqrt_pow_eq_rpow hε,
    Real.mul_rpow (by positivity) hε.le]
  have hεpow : 0 < ε ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos hε _
  have hπpow : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  field_simp [hεpow.ne', hπpow.ne']

private theorem gaussian_ball_normalized_tendsto {d : ℕ} :
    Tendsto (fun R : ℝ =>
      (∫ p in Metric.ball (0 : GKEK.Pos d) R,
        Real.exp (-‖p‖ ^ 2 / 2) ∂volume) /
          (2 * Real.pi) ^ ((d : ℝ) / 2)) atTop (𝓝 1) := by
  have hconst : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have h := (gaussian_ball_integral_tendsto (d := d)).div_const
    ((2 * Real.pi) ^ ((d : ℝ) / 2))
  simpa [hconst.ne'] using h

private theorem truncated_gaussian_limit {d : ℕ} {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ =>
      (∫ p in Metric.ball (0 : GKEK.Pos d) r,
        Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume) /
          (2 * Real.pi * ε) ^ ((d : ℝ) / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply tendsto_nhdsGT_zero_of_comp_inv_tendsto_atTop
  have hrad : Tendsto (fun x : ℝ => r * Real.sqrt x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hr Real.tendsto_sqrt_atTop
  have hgaussian := gaussian_ball_normalized_tendsto (d := d).comp hrad
  refine hgaussian.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hscale := truncated_gaussian_normalized_scale (d := d) hr (inv_pos.mpr hx)
  have hball : r / Real.sqrt x⁻¹ = r * Real.sqrt x := by
    rw [Real.sqrt_inv, div_inv_eq_mul]
  rw [Function.comp_apply]
  calc
    (∫ p in Metric.ball (0 : GKEK.Pos d) (r * Real.sqrt x),
      Real.exp (-‖p‖ ^ 2 / 2) ∂volume) /
        (2 * Real.pi) ^ ((d : ℝ) / 2) =
      (∫ p in Metric.ball (0 : GKEK.Pos d) (r / Real.sqrt x⁻¹),
        Real.exp (-‖p‖ ^ 2 / 2) ∂volume) /
          (2 * Real.pi) ^ ((d : ℝ) / 2) := by rw [← hball]
    _ = _ := hscale.symm

private theorem phase_product_integral_factor {d : ℕ} (U : GKEK.Pos d → ℝ)
    (q₀ : GKEK.Pos d) (r ε : ℝ) (_hε : 0 < ε) :
    (∫ x in {x : GKEK.Phase d |
        x.q ∈ Metric.ball q₀ r ∧ x.p ∈ Metric.ball (0 : GKEK.Pos d) r},
        Real.exp (-GKEK.ham U x / ε) ∂volume) =
      (∫ q in Metric.ball q₀ r, Real.exp (-U q / ε) ∂volume) *
        ∫ p in Metric.ball (0 : GKEK.Pos d) r,
          Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume := by
  let D : Set (GKEK.Phase d) := {x |
    x.q ∈ Metric.ball q₀ r ∧ x.p ∈ Metric.ball (0 : GKEK.Pos d) r}
  let toPhase : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d :=
    fun z => GKEK.Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume)
      (volume : Measure (GKEK.Phase d)) := by
    dsimp [toPhase]
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hemb : MeasurableEmbedding toPhase := by
    dsimp [toPhase]
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (GKEK.Pos d × GKEK.Pos d)).measurableEmbedding
  have hpre : toPhase ⁻¹' D =
      Metric.ball q₀ r ×ˢ Metric.ball (0 : GKEK.Pos d) r := by
    ext z
    simp [D, toPhase, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hpoint (z : GKEK.Pos d × GKEK.Pos d) :
      Real.exp (-GKEK.ham U (toPhase z) / ε) =
        Real.exp (-U z.1 / ε) * Real.exp (-‖z.2‖ ^ 2 / (2 * ε)) := by
    simp only [GKEK.ham, toPhase, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    have hexp : -(U z.1 + ‖z.2‖ ^ 2 / 2) / ε =
        -U z.1 / ε + -‖z.2‖ ^ 2 / (2 * ε) := by ring
    rw [hexp]
    rw [Real.exp_add]
  have hfactor_integrand :
      (∫ z in Metric.ball q₀ r ×ˢ Metric.ball (0 : GKEK.Pos d) r,
        Real.exp (-GKEK.ham U (toPhase z) / ε) ∂(volume.prod volume)) =
      ∫ z in Metric.ball q₀ r ×ˢ Metric.ball (0 : GKEK.Pos d) r,
        Real.exp (-U z.1 / ε) * Real.exp (-‖z.2‖ ^ 2 / (2 * ε))
          ∂(volume.prod volume) := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => hpoint z
  have hphase := (hmp.setIntegral_preimage_emb hemb
    (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε)) D).symm
  rw [hpre] at hphase
  calc
    (∫ x in D, Real.exp (-GKEK.ham U x / ε) ∂volume) =
        ∫ z in Metric.ball q₀ r ×ˢ Metric.ball (0 : GKEK.Pos d) r,
          Real.exp (-GKEK.ham U (toPhase z) / ε) ∂(volume.prod volume) := hphase
    _ = ∫ z in Metric.ball q₀ r ×ˢ Metric.ball (0 : GKEK.Pos d) r,
          Real.exp (-U z.1 / ε) * Real.exp (-‖z.2‖ ^ 2 / (2 * ε))
            ∂(volume.prod volume) := hfactor_integrand
    _ = (∫ q in Metric.ball q₀ r, Real.exp (-U q / ε) ∂volume) *
          ∫ p in Metric.ball (0 : GKEK.Pos d) r,
            Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume := by
      rw [← Measure.prod_restrict (μ := volume) (ν := volume)]
      simpa only using
        (integral_prod_mul (μ := volume.restrict (Metric.ball q₀ r))
          (ν := volume.restrict (Metric.ball (0 : GKEK.Pos d) r))
          (fun q : GKEK.Pos d => Real.exp (-U q / ε))
          (fun p : GKEK.Pos d => Real.exp (-‖p‖ ^ 2 / (2 * ε))))

/-- The gaussian truncation step in the proof of Theorem (thm:well-mass): on the product of the
position and momentum balls, the Gibbs mass factors exactly, and the normalized truncated momentum
Gaussian tends to one as `ε` decreases to zero. -/
theorem well_mass_gaussian_truncation {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (q_a : GKEK.Pos d) (r ε : ℝ)
    (hr : 0 < r) (hε : 0 < ε) :
    let D_r : Set (GKEK.Phase d) :=
      {x | x.q ∈ Metric.ball q_a r ∧ x.p ∈ Metric.ball (0 : GKEK.Pos d) r}
    (∫ _x in D_r, (1 : ℝ) ∂GKEK.gibbs U ε) =
      (∫ q in Metric.ball q_a r, Real.exp (-U q / ε) ∂volume) *
        (∫ p in Metric.ball (0 : GKEK.Pos d) r,
          Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume) ∧
      Filter.Tendsto (fun ε : ℝ =>
        (∫ p in Metric.ball (0 : GKEK.Pos d) r,
          Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume) /
            (2 * Real.pi * ε) ^ ((d : ℝ) / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  dsimp only
  constructor
  · have hD : MeasurableSet {x : GKEK.Phase d |
        x.q ∈ Metric.ball q_a r ∧ x.p ∈ Metric.ball (0 : GKEK.Pos d) r} :=
      phase_ball_product_measurable q_a r
    calc
      (∫ x in {x : GKEK.Phase d |
        x.q ∈ Metric.ball q_a r ∧ x.p ∈ Metric.ball (0 : GKEK.Pos d) r},
        (1 : ℝ) ∂GKEK.gibbs U ε) =
          ∫ x in {x : GKEK.Phase d |
            x.q ∈ Metric.ball q_a r ∧ x.p ∈ Metric.ball (0 : GKEK.Pos d) r},
            Real.exp (-GKEK.ham U x / ε) ∂volume :=
              gibbs_set_integral_one_eq_density U hU_lip ε _ hD
      _ = (∫ q in Metric.ball q_a r, Real.exp (-U q / ε) ∂volume) *
            ∫ p in Metric.ball (0 : GKEK.Pos d) r,
              Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume :=
                phase_product_integral_factor U q_a r ε hε
  · exact truncated_gaussian_limit hr

end GKEK.Internal.Wells

end
