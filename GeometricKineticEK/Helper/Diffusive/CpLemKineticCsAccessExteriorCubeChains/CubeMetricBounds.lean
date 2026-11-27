/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-! # Metric bounds for cubes in the exterior chain construction -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology Metric

private theorem kineticCsExteriorCubePositionNormBound {d : ℕ} (x : GKEK.Pos d)
    {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i : Fin d, |x i| ≤ r) :
    ‖x‖ ≤ ((d : ℝ) + 1) * r := by
  have hs : ‖x‖ ^ 2 = ∑ i : Fin d, |x i| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hsum : ∑ i : Fin d, |x i| ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    calc
      ∑ i : Fin d, |x i| ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (sq_le_sq₀ (abs_nonneg _) hr).2 (hx i)
      _ = (d : ℝ) * r ^ 2 := by simp
  have hsq : ‖x‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * r ^ 2 := by
    rw [hs]
    calc
      ∑ i : Fin d, |x i| ^ 2 ≤ (d : ℝ) * r ^ 2 := hsum
      _ ≤ ((d : ℝ) + 1) ^ 2 * r ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
        nlinarith [sq_nonneg (d : ℝ)]
  nlinarith [norm_nonneg x, mul_nonneg (by positivity : 0 ≤ (d : ℝ) + 1) hr]

private theorem kineticCsExteriorCubePhaseDistanceBound {d : ℕ}
    (x y : GKEK.Phase d) {r : ℝ} (hr : 0 ≤ r)
    (hq : ∀ i : Fin d, |x.q i - y.q i| ≤ r)
    (hp : ∀ i : Fin d, |x.p i - y.p i| ≤ r) :
    dist x y ≤ 5 * ((d : ℝ) + 1) * r := by
  have hqnorm := kineticCsExteriorCubePositionNormBound (x.q - y.q) hr hq
  have hpnorm := kineticCsExteriorCubePositionNormBound (x.p - y.p) hr hp
  have hprod : ‖x - y‖ ^ 2 = ‖x.q - y.q‖ ^ 2 + ‖x.p - y.p‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [GKEK.Phase.q, GKEK.Phase.p]
  rw [dist_eq_norm]
  have hD : 0 ≤ ((d : ℝ) + 1) * r := by positivity
  have hqSq := (sq_le_sq₀ (norm_nonneg (x.q - y.q)) hD).2 hqnorm
  have hpSq := (sq_le_sq₀ (norm_nonneg (x.p - y.p)) hD).2 hpnorm
  have hfinal : ‖x - y‖ ^ 2 ≤ (5 * ((d : ℝ) + 1) * r) ^ 2 := by
    rw [hprod]
    nlinarith [hqSq, hpSq, sq_nonneg (((d : ℝ) + 1) * r)]
  exact (sq_le_sq₀ (norm_nonneg (x - y)) (by positivity)).1 hfinal

private theorem kineticCsExteriorCubeDoubledMetricBound {d : ℕ}
    (c x : GKEK.Phase d) {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ GKEK.Internal.Wells.phaseProductCube c (2 * r) (2 * r)) :
    dist x c ≤ 10 * ((d : ℝ) + 1) * r := by
  rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx
  calc
    dist x c ≤ 5 * ((d : ℝ) + 1) * (2 * r) :=
      kineticCsExteriorCubePhaseDistanceBound x c (by positivity) (fun i => (hx.1 i).le)
        (fun i => (hx.2 i).le)
    _ = 10 * ((d : ℝ) + 1) * r := by ring

/-- The center and closure of a doubled product cube stay within a uniform phase-space ball. This is
the metric estimate used by the exterior cube chains step in the proof of Lemma
(cp:lem:kinetic-cs-access), for the exterior cube chain argument. -/
theorem kineticCsExteriorCubeMetricBounds {d : ℕ} (a y : GKEK.Phase d) (ρ : ℝ)
    (hρ : 0 < ρ) (hy : y ∈ GKEK.Internal.Wells.phaseProductCube a ρ ρ) :
    a ∈ Metric.closedBall y (25 * ((d : ℝ) + 1) * ρ) ∧
      closure (GKEK.Internal.Wells.phaseProductCube a (2 * (2 * ρ)) (2 * (2 * ρ))) ⊆
        Metric.closedBall y (25 * ((d : ℝ) + 1) * ρ) := by
  rw [GKEK.Internal.Wells.mem_phaseProductCube] at hy
  have hq : ∀ i : Fin d, |a.q i - y.q i| ≤ ρ := by
    intro i
    simpa only [abs_sub_comm] using (hy.1 i).le
  have hp : ∀ i : Fin d, |a.p i - y.p i| ≤ ρ := by
    intro i
    simpa only [abs_sub_comm] using (hy.2 i).le
  have hcenter := kineticCsExteriorCubePhaseDistanceBound a y (le_of_lt hρ) hq hp
  constructor
  · apply Metric.mem_closedBall.mpr
    have hscale : 0 ≤ ((d : ℝ) + 1) * ρ := by positivity
    exact le_trans hcenter (by nlinarith)
  · apply closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    apply Metric.mem_closedBall.mpr
    have hxa : dist x a ≤ 20 * ((d : ℝ) + 1) * ρ := by
      calc
        dist x a ≤ 10 * ((d : ℝ) + 1) * (2 * ρ) :=
          kineticCsExteriorCubeDoubledMetricBound a x (by positivity) (by simpa [two_mul] using hx)
        _ = 20 * ((d : ℝ) + 1) * ρ := by ring
    calc
      dist x y ≤ dist x a + dist a y := dist_triangle _ _ _
      _ ≤ 20 * ((d : ℝ) + 1) * ρ + 5 * ((d : ℝ) + 1) * ρ :=
        add_le_add hxa hcenter
      _ = 25 * ((d : ℝ) + 1) * ρ := by ring

end GKEK.Internal.Diffusive
