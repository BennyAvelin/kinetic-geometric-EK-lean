/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Frozen.Defs.Phase_mk

/-! # Shrinking fixed-tilt ellipsoids -/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Corner

private def terminalShear {d : ℕ} (q : GKEK.Pos d) (θ : ℝ) (x : GKEK.Phase d) :
    GKEK.Phase d :=
  GKEK.Phase.mk (x.q - q) (x.p + θ • (x.q - q))

private def terminalLift {d : ℕ} (q : GKEK.Pos d) (θ : ℝ) (y : GKEK.Phase d) :
    GKEK.Phase d :=
  GKEK.Phase.mk (q + y.q) (y.p - θ • y.q)

private theorem terminalPhase_ext {d : ℕ} {x y : GKEK.Phase d}
    (hq : x.q = y.q) (hp : x.p = y.p) : x = y := by
  apply WithLp.ofLp_injective
  exact Prod.ext hq hp

@[simp] private theorem terminalPhase_mk_q {d : ℕ} (a b : GKEK.Pos d) :
    (GKEK.Phase.mk a b).q = a := rfl

@[simp] private theorem terminalPhase_mk_p {d : ℕ} (a b : GKEK.Pos d) :
    (GKEK.Phase.mk a b).p = b := rfl

@[simp] private theorem terminalPhase_zero_q {d : ℕ} :
    (0 : GKEK.Phase d).q = 0 := rfl

@[simp] private theorem terminalPhase_zero_p {d : ℕ} :
    (0 : GKEK.Phase d).p = 0 := rfl

private theorem terminalShear_lift {d : ℕ} (q : GKEK.Pos d) (θ : ℝ)
    (y : GKEK.Phase d) : terminalShear q θ (terminalLift q θ y) = y := by
  apply terminalPhase_ext
  · simp [terminalShear, terminalLift]
  · simp [terminalShear, terminalLift]

private theorem terminalLift_shear {d : ℕ} (q : GKEK.Pos d) (θ : ℝ)
    (x : GKEK.Phase d) : terminalLift q θ (terminalShear q θ x) = x := by
  apply terminalPhase_ext
  · simp [terminalShear, terminalLift]
  · simp [terminalShear, terminalLift]

private theorem continuous_terminalLift {d : ℕ} (q : GKEK.Pos d) (θ : ℝ) :
    Continuous (terminalLift q θ) := by
  have hq : Continuous (fun y : GKEK.Phase d => y.q) := by
    change Continuous (fun y : GKEK.Phase d => (WithLp.ofLp y).1)
    exact continuous_fst.comp (WithLp.prod_lipschitzWith_ofLp 2 _ _).continuous
  have hp : Continuous (fun y : GKEK.Phase d => y.p) := by
    change Continuous (fun y : GKEK.Phase d => (WithLp.ofLp y).2)
    exact continuous_snd.comp (WithLp.prod_lipschitzWith_ofLp 2 _ _).continuous
  have hm : Continuous (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) := by
    change Continuous (WithLp.toLp 2)
    exact (WithLp.prod_lipschitzWith_toLp 2 _ _).continuous
  exact hm.comp ((continuous_const.add hq).prodMk
    (hp.sub ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq)))

private theorem terminalEllipsoid_eq_image {d : ℕ} (q : GKEK.Pos d) (θ r : ℝ)
    (hr : 0 ≤ r) :
    GKEK.tiltedEllipsoid q θ r =
      terminalLift q θ '' Metric.closedBall (0 : GKEK.Phase d) r := by
  ext x
  constructor
  · intro hx
    refine ⟨terminalShear q θ x, ?_, terminalLift_shear q θ x⟩
    have hsq : ‖terminalShear q θ x‖ ^ 2 ≤ r ^ 2 := by
      change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 at hx
      simpa [terminalShear, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
        WithLp.prod_norm_sq_eq_of_L2] using hx
    have hn : ‖terminalShear q θ x‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg _) hr).mp hsq
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  · rintro ⟨y, hy, rfl⟩
    have hn : ‖y‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hsq : ‖y‖ ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hr).mpr hn
    change ‖(terminalLift q θ y).q - q‖ ^ 2 +
      ‖(terminalLift q θ y).p + θ • ((terminalLift q θ y).q - q)‖ ^ 2 ≤ r ^ 2
    simpa [terminalLift, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      WithLp.prod_norm_sq_eq_of_L2] using hsq

/-- The shrink step in the proof of equation (eq:terminals): for a fixed positive tilt, sufficiently
small tilted ellipsoids contain their center, are connected, and lie in any prescribed neighborhood
of that center. -/
theorem terminalsShrink {d : ℕ} (q : GKEK.Pos d) (θ : ℝ) (_hθ : 0 < θ)
    (V : Set (GKEK.Phase d)) (hV : V ∈ 𝓝 (GKEK.Phase.mk q 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      GKEK.Phase.mk q 0 ∈ GKEK.tiltedEllipsoid q θ r ∧
      IsConnected (GKEK.tiltedEllipsoid q θ r) ∧
      GKEK.tiltedEllipsoid q θ r ⊆ V := by
  have hzero : terminalLift q θ 0 = GKEK.Phase.mk q 0 := by
    apply terminalPhase_ext
    · simp [terminalLift]
    · simp [terminalLift]
  have hpre : terminalLift q θ ⁻¹' V ∈ 𝓝 (0 : GKEK.Phase d) := by
    have hV' : ∀ᶠ y : GKEK.Phase d in 𝓝 (terminalLift q θ 0), y ∈ V := by
      rw [hzero]
      exact Filter.eventually_mem_set.mpr hV
    exact (continuous_terminalLift q θ).continuousAt.eventually hV'
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨ρ, hρ, ?_⟩
  intro r hr hrρ
  have hball : (Metric.closedBall (0 : GKEK.Phase d) r).Nonempty := by
    refine ⟨0, ?_⟩
    simp [Metric.mem_closedBall, hr.le]
  have hconnBall : IsConnected (Metric.closedBall (0 : GKEK.Phase d) r) :=
    (convex_closedBall (0 : GKEK.Phase d) r).isConnected hball
  have himage : IsConnected (terminalLift q θ '' Metric.closedBall (0 : GKEK.Phase d) r) :=
    hconnBall.image _ (continuous_terminalLift q θ).continuousOn
  have hset : GKEK.tiltedEllipsoid q θ r =
      terminalLift q θ '' Metric.closedBall (0 : GKEK.Phase d) r :=
    terminalEllipsoid_eq_image q θ r hr.le
  refine ⟨?_, ?_, ?_⟩
  · change ‖(GKEK.Phase.mk q 0).q - q‖ ^ 2 +
      ‖(GKEK.Phase.mk q 0).p + θ • ((GKEK.Phase.mk q 0).q - q)‖ ^ 2 ≤ r ^ 2
    simp only [terminalPhase_mk_q, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, terminalPhase_mk_p, smul_zero, add_zero]
    positivity
  · rw [hset]
    exact himage
  · intro x hx
    rw [hset] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hyNorm : ‖y‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hyBall : y ∈ Metric.ball (0 : GKEK.Phase d) ρ := by
      apply (Metric.mem_ball).2
      simpa [dist_eq_norm] using lt_of_le_of_lt hyNorm hrρ
    have hyV : terminalLift q θ y ∈ V := hρV hyBall
    exact hyV

end GKEK.Internal.Examples.Corner

end
