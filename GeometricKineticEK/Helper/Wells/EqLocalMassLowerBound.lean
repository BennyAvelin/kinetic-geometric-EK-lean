/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.gibbs
public import GeometricKineticEK.Frozen.Defs.Phase_mk

/-!
# Local lower bound for the Gibbs mass of a sublevel component
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem local_lipschitz_bound {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (qₐ : GKEK.Pos d) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
      ∀ q, dist q qₐ < δ → |U q - U qₐ| ≤ L * dist q qₐ := by
  obtain ⟨K, s, hs, hK⟩ := hU_lip qₐ
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ, K, hδ, K.2, ?_⟩
  intro q hq
  have hqmem : q ∈ s := hδs (Metric.mem_ball.mpr hq)
  have hqₐmem : qₐ ∈ s := hδs (Metric.mem_ball_self hδ)
  have hdist := hK.dist_le_mul q hqmem qₐ hqₐmem
  simpa [Real.dist_eq] using hdist

private theorem phase_product_balls_volume {d : ℕ} (qₐ : GKEK.Pos d) (r s : ℝ) :
    volume {x : GKEK.Phase d | x.q ∈ Metric.ball qₐ r ∧
      x.p ∈ Metric.ball (0 : GKEK.Pos d) s} =
      volume (Metric.ball qₐ r) * volume (Metric.ball (0 : GKEK.Pos d) s) := by
  let e : GKEK.Phase d ≃ₜ GKEK.Pos d × GKEK.Pos d :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let S : Set (GKEK.Pos d × GKEK.Pos d) :=
    Metric.ball qₐ r ×ˢ Metric.ball (0 : GKEK.Pos d) s
  have hS : MeasurableSet S := by
    exact measurableSet_ball.prod measurableSet_ball
  have hset : {x : GKEK.Phase d | x.q ∈ Metric.ball qₐ r ∧
      x.p ∈ Metric.ball (0 : GKEK.Pos d) s} = e ⁻¹' S := by
    ext x
    simp [S, e, GKEK.Phase.q, GKEK.Phase.p, WithLp.homeomorphProd]
  rw [hset]
  change volume ((@WithLp.ofLp 2 (GKEK.Pos d × GKEK.Pos d)) ⁻¹' S) = _
  rw [(WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)).measure_preimage
    hS.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod]

private theorem position_ball_volume {d : ℕ} (q : GKEK.Pos d) {r : ℝ}
    (hr : 0 < r) :
    volume (Metric.ball q r) = volume (Metric.ball (0 : GKEK.Pos d) 1) *
      ENNReal.ofReal r ^ d := by
  rw [Measure.addHaar_ball_of_pos volume q hr]
  have hdim : Module.finrank ℝ (GKEK.Pos d) = d := by simp [GKEK.Pos]
  rw [hdim, ENNReal.ofReal_pow hr.le]
  ac_rfl

private theorem radius_power_product {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ε ^ d * ENNReal.ofReal (Real.sqrt ε) ^ d =
      ENNReal.ofReal (ε ^ (3 * (d : ℝ) / 2)) := by
  rw [← ENNReal.ofReal_pow hε.le,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg ε),
    ← ENNReal.ofReal_mul (pow_nonneg hε.le d)]
  congr 1
  calc
    ε ^ d * (Real.sqrt ε) ^ d = ε ^ (d : ℝ) * ε ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast ε d, ← Real.rpow_natCast (Real.sqrt ε) d,
        ← Real.rpow_div_two_eq_sqrt (d : ℝ) hε.le]
    _ = ε ^ ((d : ℝ) + (d : ℝ) / 2) := (Real.rpow_add hε _ _).symm
    _ = ε ^ (3 * (d : ℝ) / 2) := by congr 1; ring

/-- The Gibbs mass of the component containing `(qₐ,0)` has the local lower bound equation
(eq:local-mass-lower-bound). -/
theorem local_mass_lower_bound {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (qₐ : GKEK.Pos d) (lam : ℝ)
    (hqa_lt : U qₐ < lam) :
    ∃ L ε₀ : ℝ, 0 ≤ L ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let Kₐ := connectedComponentIn
          {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk qₐ 0)
        GKEK.gibbs U ε Kₐ ≥
          (volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
            ENNReal.ofReal
              (Real.exp (-L - 1 / 2) * ε ^ (3 * (d : ℝ) / 2) *
                Real.exp (-U qₐ / ε)) := by
  classical
  obtain ⟨δ, L, hδ, hL, hLip⟩ := local_lipschitz_bound U hU_lip qₐ
  have hgap : 0 < lam - U qₐ := by linarith
  have hcoef : 0 < L + 1 := by linarith
  let ε₀ := min 1 (min (δ / 2) ((lam - U qₐ) / (2 * (L + 1))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  have hε₀_le_one : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_le_δ : ε₀ ≤ δ / 2 := by
    exact (min_le_right 1 _).trans (min_le_left _ _)
  have hε₀_le_gap : ε₀ ≤ (lam - U qₐ) / (2 * (L + 1)) := by
    exact (min_le_right 1 _).trans (min_le_right _ _)
  refine ⟨L, ε₀, hL, hε₀, hε₀_le_one, ?_⟩
  intro ε hε hεle
  let Q : Set (GKEK.Phase d) := {x | x.q ∈ Metric.ball qₐ ε ∧
    x.p ∈ Metric.ball (0 : GKEK.Pos d) (Real.sqrt ε)}
  let Kₐ : Set (GKEK.Phase d) := connectedComponentIn
    {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk qₐ 0)
  have hε_δhalf : ε ≤ δ / 2 := le_trans hεle hε₀_le_δ
  have hε_δ : ε < δ := by linarith
  have hεgap : (L + 1) * ε ≤ (lam - U qₐ) / 2 := by
    calc
      (L + 1) * ε ≤ (L + 1) * ε₀ :=
        mul_le_mul_of_nonneg_left hεle (le_of_lt hcoef)
      _ ≤ (L + 1) * ((lam - U qₐ) / (2 * (L + 1))) :=
        mul_le_mul_of_nonneg_left hε₀_le_gap (le_of_lt hcoef)
      _ = (lam - U qₐ) / 2 := by field_simp [ne_of_gt hcoef]
  have hrectangle_energy (x : GKEK.Phase d) (hx : x ∈ Q) :
      GKEK.ham U x ≤ U qₐ + (L + 1 / 2) * ε := by
    have hqdist : dist x.q qₐ < ε := Metric.mem_ball.mp hx.1
    have hUq : |U x.q - U qₐ| ≤ L * ε := by
      calc
        |U x.q - U qₐ| ≤ L * dist x.q qₐ :=
          hLip x.q (lt_trans hqdist hε_δ)
        _ ≤ L * ε := mul_le_mul_of_nonneg_left hqdist.le hL
    have hUq_le : U x.q ≤ U qₐ + L * ε := by
      have := (abs_le.mp hUq).2
      linarith
    have hpdist : dist x.p 0 < Real.sqrt ε := Metric.mem_ball.mp hx.2
    have hpnorm : ‖x.p‖ < Real.sqrt ε := by simpa using hpdist
    have hsquare : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
    have hpnorm_sq : ‖x.p‖ ^ 2 ≤ ε := by
      nlinarith [hsquare, norm_nonneg x.p, Real.sqrt_nonneg ε]
    dsimp [GKEK.ham]
    nlinarith
  have hQ_energy_lt (x : GKEK.Phase d) (hx : x ∈ Q) : GKEK.ham U x < lam := by
    have henergy := hrectangle_energy x hx
    have hcoef' : L + 1 / 2 ≤ L + 1 := by linarith
    have hstep : (L + 1 / 2) * ε ≤ (L + 1) * ε :=
      mul_le_mul_of_nonneg_right hcoef' hε.le
    have hgap' : (L + 1 / 2) * ε < lam - U qₐ := by
      calc
        (L + 1 / 2) * ε ≤ (L + 1) * ε := hstep
        _ ≤ (lam - U qₐ) / 2 := hεgap
        _ < lam - U qₐ := by linarith
    linarith
  have hQsub : Q ⊆ {x : GKEK.Phase d | GKEK.ham U x ≤ lam} := by
    intro x hx
    exact (hQ_energy_lt x hx).le
  have hcenter : GKEK.Phase.mk qₐ 0 ∈ Q := by
    constructor
    · simpa [Q, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using
        (Metric.mem_ball_self hε : qₐ ∈ Metric.ball qₐ ε)
    · simpa [Q, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using
        (Metric.mem_ball_self (Real.sqrt_pos.2 hε) :
          (0 : GKEK.Pos d) ∈ Metric.ball (0 : GKEK.Pos d) (Real.sqrt ε))
  let e : GKEK.Phase d ≃ₜ GKEK.Pos d × GKEK.Pos d :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hQeq : Q = e ⁻¹' (Metric.ball qₐ ε ×ˢ
      Metric.ball (0 : GKEK.Pos d) (Real.sqrt ε)) := by
    ext x
    simp [Q, e, WithLp.homeomorphProd, GKEK.Phase.q, GKEK.Phase.p]
  have hballq : IsConnected (Metric.ball qₐ ε) := by
    exact (convex_ball qₐ ε).isConnected ⟨qₐ, Metric.mem_ball_self hε⟩
  have hballp : IsConnected (Metric.ball (0 : GKEK.Pos d) (Real.sqrt ε)) := by
    exact (convex_ball (0 : GKEK.Pos d) (Real.sqrt ε)).isConnected
      ⟨0, Metric.mem_ball_self (Real.sqrt_pos.2 hε)⟩
  have hQconn : IsConnected Q := by
    rw [hQeq]
    exact e.isConnected_preimage.mpr (hballq.prod hballp)
  have hcomponent : Q ⊆ Kₐ := by
    exact hQconn.isPreconnected.subset_connectedComponentIn hcenter hQsub
  have hq_cont : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    fun_prop
  have hp_cont : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  have hQmeas : MeasurableSet Q := by
    dsimp [Q]
    exact measurableSet_ball.preimage hq_cont.measurable |>.inter
      (measurableSet_ball.preimage hp_cont.measurable)
  have hham_cont : Continuous (GKEK.ham U) := by
    have hU_cont : Continuous U := hU_lip.continuous
    unfold GKEK.ham
    fun_prop
  have hdensity : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) := by
    have hreal : Measurable (fun x : GKEK.Phase d =>
        Real.exp (-GKEK.ham U x / ε)) := by
      have hcont : Continuous (fun x : GKEK.Phase d =>
          Real.exp (-GKEK.ham U x / ε)) := by
        fun_prop
      exact hcont.measurable
    exact ENNReal.measurable_ofReal.comp hreal
  let f : ℝ := Real.exp (-L - 1 / 2) * Real.exp (-U qₐ / ε)
  have hf : 0 ≤ f := by positivity
  have hdensity_lower (x : GKEK.Phase d) (hx : x ∈ Q) :
      ENNReal.ofReal f ≤ ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) := by
    have henergy := hrectangle_energy x hx
    have hdiv := div_le_div_of_nonneg_right henergy hε.le
    have hexp : -L - 1 / 2 - U qₐ / ε ≤ -GKEK.ham U x / ε := by
      calc
        -L - 1 / 2 - U qₐ / ε =
            -((U qₐ + (L + 1 / 2) * ε) / ε) := by field_simp [hε.ne']; ring
        _ ≤ -(GKEK.ham U x / ε) := neg_le_neg hdiv
        _ = -GKEK.ham U x / ε := by ring
    have hreal : f ≤ Real.exp (-GKEK.ham U x / ε) := by
      dsimp [f]
      calc
        Real.exp (-L - 1 / 2) * Real.exp (-U qₐ / ε) =
            Real.exp (-L - 1 / 2 - U qₐ / ε) := by
              rw [← Real.exp_add]
              congr 1; ring
        _ ≤ Real.exp (-GKEK.ham U x / ε) := Real.exp_le_exp.mpr hexp
    exact ENNReal.ofReal_le_ofReal hreal
  have hmassQ : ENNReal.ofReal f * volume Q ≤ GKEK.gibbs U ε Q := by
    rw [show GKEK.gibbs U ε Q =
      ∫⁻ x in Q, ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ∂volume by
        simp [GKEK.gibbs, hQmeas]]
    calc
      ENNReal.ofReal f * volume Q = ∫⁻ x in Q, ENNReal.ofReal f ∂volume :=
        (setLIntegral_const Q _).symm
      _ ≤ ∫⁻ x in Q, ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ∂volume :=
        setLIntegral_mono hdensity (fun x hx => hdensity_lower x hx)
  have hvolumeQ : volume Q = (volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
      ENNReal.ofReal (ε ^ (3 * (d : ℝ) / 2)) := by
    calc
      volume Q = volume (Metric.ball qₐ ε) *
          volume (Metric.ball (0 : GKEK.Pos d) (Real.sqrt ε)) :=
        phase_product_balls_volume qₐ ε (Real.sqrt ε)
      _ = (volume (Metric.ball (0 : GKEK.Pos d) 1) * ENNReal.ofReal ε ^ d) *
          (volume (Metric.ball (0 : GKEK.Pos d) 1) *
            ENNReal.ofReal (Real.sqrt ε) ^ d) := by
        rw [position_ball_volume qₐ hε,
          position_ball_volume (0 : GKEK.Pos d) (Real.sqrt_pos.2 hε)]
      _ = (volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
          (ENNReal.ofReal ε ^ d * ENNReal.ofReal (Real.sqrt ε) ^ d) := by ring
      _ = (volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
          ENNReal.ofReal (ε ^ (3 * (d : ℝ) / 2)) := by rw [radius_power_product hε]
  have htarget :
      (volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
        ENNReal.ofReal (Real.exp (-L - 1 / 2) * ε ^ (3 * (d : ℝ) / 2) *
          Real.exp (-U qₐ / ε)) = ENNReal.ofReal f * volume Q := by
    rw [hvolumeQ]
    calc
      (volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
          ENNReal.ofReal (Real.exp (-L - 1 / 2) * ε ^ (3 * (d : ℝ) / 2) *
            Real.exp (-U qₐ / ε)) =
        (volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
          ENNReal.ofReal (f * ε ^ (3 * (d : ℝ) / 2)) := by
            congr 2
            dsimp [f]
            ring
      _ = (volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
          (ENNReal.ofReal f * ENNReal.ofReal (ε ^ (3 * (d : ℝ) / 2))) := by
            rw [ENNReal.ofReal_mul hf]
      _ = ENNReal.ofReal f *
          ((volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
            ENNReal.ofReal (ε ^ (3 * (d : ℝ) / 2))) := by ac_rfl
  calc
    GKEK.gibbs U ε Kₐ ≥ GKEK.gibbs U ε Q := measure_mono hcomponent
    _ ≥ (volume (Metric.ball (0 : GKEK.Pos d) 1)) ^ 2 *
        ENNReal.ofReal (Real.exp (-L - 1 / 2) * ε ^ (3 * (d : ℝ) / 2) *
          Real.exp (-U qₐ / ε)) := by rw [htarget]; exact hmassQ

end GKEK.Internal.Wells

end
