/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularityEllipsoidExpansion

/-! # Noncharacteristic fraction in the new past cylinder

The noncharacteristic boundary fraction. At a noncharacteristic boundary point `z` of a tilted
terminal, the inward momentum ball `|η + (r_*/2) p̂/|p̂|| < r_*/4` has relative volume `4^{-d}` in
the ball `|η| < r_*`, and for all sufficiently small `ℓ` its scaled image under
`(τ, ξ, η) ↦ (q_z - ℓ²τ p_z - ℓ³ξ, p_z + ℓη)` lies in the interior of the terminal for every
`2r_*² ≤ -τ < 3r_*²` and `|ξ| < r_*³`. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace GKEK.Internal.Regularity

section Helpers

variable {d : ℕ}

/-- The defining function of the tilted ellipsoid is continuous. -/
private theorem krBncDefining_continuous (qᵢ : GKEK.Pos d) (θ : ℝ) :
    Continuous (fun x : GKEK.Phase d =>
      ‖x.q - qᵢ‖ ^ 2 + ‖x.p + θ • (x.q - qᵢ)‖ ^ 2) := by
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  fun_prop

/-- A frontier point of the tilted ellipsoid lies on the level set `Θ = r²`. -/
private theorem krBncFrontier_eq {qᵢ : GKEK.Pos d} {θ r : ℝ} {z : GKEK.Phase d}
    (hz : z ∈ frontier (GKEK.tiltedEllipsoid qᵢ θ r)) :
    ‖z.q - qᵢ‖ ^ 2 + ‖z.p + θ • (z.q - qᵢ)‖ ^ 2 = r ^ 2 := by
  have hclosed : IsClosed (GKEK.tiltedEllipsoid qᵢ θ r) :=
    isClosed_le (krBncDefining_continuous qᵢ θ) continuous_const
  have hzmem : z ∈ GKEK.tiltedEllipsoid qᵢ θ r := hclosed.frontier_subset hz
  refine le_antisymm hzmem ?_
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have hopen : IsOpen {x : GKEK.Phase d |
      ‖x.q - qᵢ‖ ^ 2 + ‖x.p + θ • (x.q - qᵢ)‖ ^ 2 < r ^ 2} :=
    isOpen_lt (krBncDefining_continuous qᵢ θ) continuous_const
  have hsub : {x : GKEK.Phase d | ‖x.q - qᵢ‖ ^ 2 + ‖x.p + θ • (x.q - qᵢ)‖ ^ 2 < r ^ 2} ⊆
      GKEK.tiltedEllipsoid qᵢ θ r := fun x hx => by
    simp only [GKEK.tiltedEllipsoid, Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  have hzint : z ∈ interior (GKEK.tiltedEllipsoid qᵢ θ r) :=
    interior_maximal hsub hopen hlt
  exact (hz.2) hzint

/-- Points with `Θ < r²` lie in the interior of the tilted ellipsoid. -/
private theorem krBncMem_interior {qᵢ : GKEK.Pos d} {θ r : ℝ} {x : GKEK.Phase d}
    (hx : ‖x.q - qᵢ‖ ^ 2 + ‖x.p + θ • (x.q - qᵢ)‖ ^ 2 < r ^ 2) :
    x ∈ interior (GKEK.tiltedEllipsoid qᵢ θ r) := by
  have hopen : IsOpen {x : GKEK.Phase d |
      ‖x.q - qᵢ‖ ^ 2 + ‖x.p + θ • (x.q - qᵢ)‖ ^ 2 < r ^ 2} :=
    isOpen_lt (krBncDefining_continuous qᵢ θ) continuous_const
  have hsub : {x : GKEK.Phase d | ‖x.q - qᵢ‖ ^ 2 + ‖x.p + θ • (x.q - qᵢ)‖ ^ 2 < r ^ 2} ⊆
      GKEK.tiltedEllipsoid qᵢ θ r := fun x hx => by
    simp only [GKEK.tiltedEllipsoid, Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact interior_maximal hsub hopen hx

/-- Inside the inward momentum ball, `⟨a, η⟩ < -(ω/4)‖a‖` and `‖η‖ < ω`, where `ω = r_*`. -/
private theorem krBncBall_bounds {a η : GKEK.Pos d} (ha : a ≠ 0) {ω : ℝ} (hω : 0 < ω)
    (hη : η ∈ Metric.ball (-(ω / 2) • (‖a‖⁻¹ • a)) (ω / 4)) :
    inner ℝ a η < -(ω / 4) * ‖a‖ ∧ ‖η‖ < ω := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set c : GKEK.Pos d := -(ω / 2) • (‖a‖⁻¹ • a) with hc
  have hcnorm : ‖c‖ = ω / 2 := by
    rw [hc, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hapos.ne']
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    ring
  have hac : inner ℝ a c = -(ω / 2) * ‖a‖ := by
    rw [hc, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have he : ‖η - c‖ < ω / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hη
  have hinner : inner ℝ a (η - c) ≤ ‖a‖ * ‖η - c‖ := real_inner_le_norm _ _
  have hdiff : inner ℝ a η = inner ℝ a (η - c) + inner ℝ a c := by
    rw [inner_sub_right]; ring
  refine ⟨?_, ?_⟩
  · rw [hdiff, hac]
    nlinarith [mul_lt_mul_of_pos_left he hapos]
  · calc ‖η‖ = ‖(η - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖η - c‖ + ‖c‖ := norm_add_le _ _
      _ < ω / 4 + ω / 2 := by rw [hcnorm]; linarith
      _ < ω := by linarith

/-- Relative volume of the inward momentum ball: it has `4⁻ᵈ` times the volume of the ball of
radius `ω`. -/
private theorem krBncBall_volume (c : GKEK.Pos d) {ω : ℝ} (hω : 0 < ω) :
    volume (Metric.ball c (ω / 4)) =
      ENNReal.ofReal (4 : ℝ)⁻¹ ^ d * volume (Metric.ball (0 : GKEK.Pos d) ω) := by
  rw [Measure.addHaar_ball_of_pos volume c (by positivity),
    Measure.addHaar_ball_of_pos volume (0 : GKEK.Pos d) hω, finrank_euclideanSpace_fin]
  rw [← mul_assoc, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [div_pow, inv_pow]
  field_simp

/-- The linear momentum term `2ℓ⟨a, η⟩ ≤ -ℓω‖a‖/2` dominates the `O(ℓ²)` remainder of the
expansion once `ℓ K ≤ ω‖a‖/2`, where `‖δ‖ ≤ Cℓ²`, `‖η‖ ≤ 1` and `K` is the explicit constant. -/
private theorem krBncExpansion_neg {a v η δ : GKEK.Pos d} {θ ℓ C ω : ℝ} (hθ : 0 < θ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hC : 0 ≤ C) (hδ : ‖δ‖ ≤ C * ℓ ^ 2) (hη : ‖η‖ ≤ 1)
    (hin : inner ℝ a η < -(ω / 4) * ‖a‖)
    (hsmall : ℓ * (2 * ‖v‖ * C + 1 + 2 * θ * C + (1 + θ ^ 2) * C ^ 2) ≤ ω * ‖a‖ / 2) :
    2 * ℓ * inner ℝ a η + 2 * inner ℝ v δ + ℓ ^ 2 * ‖η‖ ^ 2 + 2 * θ * ℓ * inner ℝ η δ +
      (1 + θ ^ 2) * ‖δ‖ ^ 2 < 0 := by
  have hℓ2 : ℓ ^ 2 ≤ ℓ := by nlinarith
  have hℓ3 : ℓ ^ 3 ≤ ℓ ^ 2 := by nlinarith [sq_nonneg ℓ]
  have hℓ4 : ℓ ^ 4 ≤ ℓ ^ 2 := by nlinarith [sq_nonneg ℓ]
  have h1 : 2 * ℓ * inner ℝ a η < 2 * ℓ * (-(ω / 4) * ‖a‖) :=
    mul_lt_mul_of_pos_left hin (by positivity)
  have h2 : inner ℝ v δ ≤ ‖v‖ * (C * ℓ ^ 2) :=
    (real_inner_le_norm v δ).trans (mul_le_mul_of_nonneg_left hδ (norm_nonneg v))
  have h3 : ‖η‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg η) hη
  have h4 : inner ℝ η δ ≤ C * ℓ ^ 2 := by
    calc inner ℝ η δ ≤ ‖η‖ * ‖δ‖ := real_inner_le_norm η δ
      _ ≤ 1 * (C * ℓ ^ 2) :=
        mul_le_mul hη hδ (norm_nonneg δ) zero_le_one
      _ = C * ℓ ^ 2 := one_mul _
  have h5 : ‖δ‖ ^ 2 ≤ C ^ 2 * ℓ ^ 2 := by
    calc ‖δ‖ ^ 2 ≤ (C * ℓ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg δ) hδ 2
      _ = C ^ 2 * ℓ ^ 4 := by ring
      _ ≤ C ^ 2 * ℓ ^ 2 := mul_le_mul_of_nonneg_left hℓ4 (sq_nonneg C)
  have h6 : 2 * θ * ℓ * inner ℝ η δ ≤ 2 * θ * C * ℓ ^ 2 := by
    calc 2 * θ * ℓ * inner ℝ η δ ≤ 2 * θ * ℓ * (C * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * θ * C * ℓ ^ 3 := by ring
      _ ≤ 2 * θ * C * ℓ ^ 2 := mul_le_mul_of_nonneg_left hℓ3 (by positivity)
  have h7 : ℓ ^ 2 * ‖η‖ ^ 2 ≤ ℓ ^ 2 := by
    calc ℓ ^ 2 * ‖η‖ ^ 2 ≤ ℓ ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ℓ)
      _ = ℓ ^ 2 := mul_one _
  have h8 : (1 + θ ^ 2) * ‖δ‖ ^ 2 ≤ (1 + θ ^ 2) * (C ^ 2 * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have h9 : ℓ * (ℓ * (2 * ‖v‖ * C + 1 + 2 * θ * C + (1 + θ ^ 2) * C ^ 2)) ≤
      ℓ * (ω * ‖a‖ / 2) := mul_le_mul_of_nonneg_left hsmall hℓ.le
  nlinarith [h1, h2, h6, h7, h8, h9]

/-- Arithmetic: `ℓ < s / (2K)` gives `ℓ K ≤ s / 2`. -/
private theorem krBncScale_small {ℓ K s : ℝ} (hK : 0 < K) (h : ℓ < s / (2 * K)) :
    ℓ * K ≤ s / 2 := by
  rw [lt_div_iff₀ (by positivity)] at h
  linarith

/-- The scaled point `(q_z - ℓ²τ p_z - ℓ³ξ, p_z + ℓη)` has first component `q_z + δq`, where
`δq = ℓ²σ p_z - ℓ³ξ` and `σ = -τ`. -/
private theorem krBncShift_eq (qz pz ξ : GKEK.Pos d) (ℓ τ : ℝ) :
    qz - (ℓ ^ 2 * τ) • pz - ℓ ^ 3 • ξ = qz + ((ℓ ^ 2 * -τ) • pz - ℓ ^ 3 • ξ) := by
  module

/-- Norm bound `‖δq‖ ≤ (‖p_z‖ + 1) ℓ²` for `δq = ℓ²σ p_z - ℓ³ξ` with `0 ≤ σ ≤ 1`,
`‖ξ‖ ≤ 1`, `0 < ℓ ≤ 1`. -/
private theorem krBncShift_norm (pz ξ : GKEK.Pos d) {ℓ σ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hξ : ‖ξ‖ ≤ 1) :
    ‖(ℓ ^ 2 * σ) • pz - ℓ ^ 3 • ξ‖ ≤ (‖pz‖ + 1) * ℓ ^ 2 := by
  have hℓ3 : ℓ ^ 3 ≤ ℓ ^ 2 := by nlinarith [sq_nonneg ℓ]
  have hsq : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  calc ‖(ℓ ^ 2 * σ) • pz - ℓ ^ 3 • ξ‖ ≤ ‖(ℓ ^ 2 * σ) • pz‖ + ‖ℓ ^ 3 • ξ‖ := norm_sub_le _ _
    _ = ℓ ^ 2 * σ * ‖pz‖ + ℓ ^ 3 * ‖ξ‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ ℓ ^ 2 * ‖pz‖ + ℓ ^ 2 := by
        have h1 : ℓ ^ 2 * σ * ‖pz‖ ≤ ℓ ^ 2 * ‖pz‖ := by
          have : ℓ ^ 2 * σ ≤ ℓ ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        have h2 : ℓ ^ 3 * ‖ξ‖ ≤ ℓ ^ 2 := by
          calc ℓ ^ 3 * ‖ξ‖ ≤ ℓ ^ 3 * 1 := mul_le_mul_of_nonneg_left hξ (by positivity)
            _ ≤ ℓ ^ 2 := by linarith
        linarith
    _ = (‖pz‖ + 1) * ℓ ^ 2 := by ring

end Helpers

/-- **Noncharacteristic fraction in the new past cylinder** (the noncharacteristic boundary
fraction). Let `z` be a boundary point of the tilted ellipsoid
`{|q - qᵢ|² + |p + θᵢ(q - qᵢ)|² ≤ rᵢ²}` with `a = p_z + θᵢ(q_z - qᵢ) ≠ 0` (noncharacteristic), and
`r_* = 1/20`. Then for every sufficiently small `ℓ`, every `τ` with `2r_*² ≤ -τ < 3r_*²`, every
`|ξ| < r_*³` and every `η` in the inward momentum ball `|η + (r_*/2) a/|a|| < r_*/4`, the scaled
point `(q_z - ℓ²τ p_z - ℓ³ξ, p_z + ℓη)` lies in the interior of the ellipsoid. The ball has relative
volume `4⁻ᵈ` in the momentum ball of radius `r_*`. The scale `ℓ₀` is chosen after `z`. -/
theorem boundaryNoncharacteristicFraction {d : ℕ} (qᵢ : GKEK.Pos d) (θᵢ rᵢ : ℝ) (hθ : 0 < θᵢ)
    (hrᵢ : 0 < rᵢ) (z : GKEK.Phase d)
    (hzboundary : z ∈ frontier (GKEK.tiltedEllipsoid qᵢ θᵢ rᵢ))
    (hpnonzero : z.p + θᵢ • (z.q - qᵢ) ≠ 0) :
    let rstar : ℝ := 1 / 20
    let a : GKEK.Pos d := z.p + θᵢ • (z.q - qᵢ)
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ₀ → ∀ τ : ℝ, 2 * rstar ^ 2 ≤ -τ →
      -τ < 3 * rstar ^ 2 → ∀ ξ : GKEK.Pos d, ‖ξ‖ < rstar ^ 3 → ∀ η : GKEK.Pos d,
        η ∈ Metric.ball (-(rstar / 2) • (‖a‖⁻¹ • a)) (rstar / 4) →
        GKEK.Phase.mk (z.q - (ℓ ^ 2 * τ) • z.p - ℓ ^ 3 • ξ) (z.p + ℓ • η) ∈
            interior (GKEK.tiltedEllipsoid qᵢ θᵢ rᵢ) ∧
          volume (Metric.ball (-(rstar / 2) • (‖a‖⁻¹ • a)) (rstar / 4)) =
            ENNReal.ofReal (4 : ℝ)⁻¹ ^ d * volume (Metric.ball (0 : GKEK.Pos d) rstar) := by
  intro rstar a
  have hω : 0 < rstar := by simp only [rstar]; norm_num
  have hd : 1 ≤ d := by
    by_contra hd0
    obtain rfl : d = 0 := by omega
    exact hpnonzero (Subsingleton.elim _ _)
  have hboundary := krBncFrontier_eq hzboundary
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr hpnonzero
  set C : ℝ := ‖z.p‖ + 1 with hCdef
  set K : ℝ := 2 * ‖(z.q - qᵢ) + θᵢ • a‖ * C + 1 + 2 * θᵢ * C + (1 + θᵢ ^ 2) * C ^ 2 with hKdef
  have hC : 0 ≤ C := by positivity
  have hK : 0 < K := by positivity
  refine ⟨min 1 (rstar * ‖a‖ / (2 * K)), lt_min one_pos (by positivity), ?_⟩
  intro ℓ hℓ hℓ₀ τ hτ1 hτ2 ξ hξ η hη
  refine ⟨?_, krBncBall_volume _ hω⟩
  have hℓ1 : ℓ ≤ 1 := (hℓ₀.trans_le (min_le_left _ _)).le
  have hℓ2 : ℓ < rstar * ‖a‖ / (2 * K) := hℓ₀.trans_le (min_le_right _ _)
  have hsmall : ℓ * K ≤ rstar * ‖a‖ / 2 :=
    krBncScale_small hK hℓ2
  obtain ⟨hin, hηω⟩ := krBncBall_bounds hpnonzero hω hη
  have hr1 : rstar ≤ 1 := by simp only [rstar]; norm_num
  have hσ0 : 0 ≤ -τ := by simp only [rstar] at hτ1; nlinarith
  have hσ1 : -τ ≤ 1 := by simp only [rstar] at hτ2; nlinarith
  have hξ1 : ‖ξ‖ ≤ 1 := by
    simp only [rstar] at hξ; have : ‖ξ‖ < 1 := by nlinarith [norm_nonneg ξ]
    exact this.le
  have hη1 : ‖η‖ ≤ 1 := by linarith
  set δq : GKEK.Pos d := ((ℓ ^ 2 * -τ) • z.p - ℓ ^ 3 • ξ) with hδq
  have hδ : ‖δq‖ ≤ C * ℓ ^ 2 := by
    rw [hδq, hCdef]; exact krBncShift_norm z.p ξ hℓ hℓ1 hσ0 hσ1 hξ1
  have hexp := Capacity.kineticRegularityEllipsoidExpansion hd qᵢ 0 z.q z.p ξ η θᵢ rᵢ ℓ (-τ)
    hθ hrᵢ hℓ hσ0 hboundary δq hδq
  have hneg := krBncExpansion_neg (a := a) (v := (z.q - qᵢ) + θᵢ • a) (η := η) (δ := δq)
    hθ hℓ hℓ1 hC hδ hη1 hin hsmall
  apply krBncMem_interior
  have hmk : (GKEK.Phase.mk (z.q - (ℓ ^ 2 * τ) • z.p - ℓ ^ 3 • ξ) (z.p + ℓ • η)).q =
      z.q + δq := krBncShift_eq z.q z.p ξ ℓ τ
  have hmkp : (GKEK.Phase.mk (z.q - (ℓ ^ 2 * τ) • z.p - ℓ ^ 3 • ξ) (z.p + ℓ • η)).p =
      z.p + ℓ • η := rfl
  rw [hmk, hmkp]
  simp only at hexp
  linarith [hexp, hneg]

end GKEK.Internal.Regularity

end
