/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularityEllipsoidExpansion

/-! # Characteristic fraction from the inward term

The characteristic boundary fraction. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace GKEK.Internal.Regularity

section Helpers

variable {d : ℕ}

private theorem bcfContinuous (qᵢ : GKEK.Pos d) (θ : ℝ) :
    Continuous fun x : GKEK.Phase d => ‖x.q - qᵢ‖ ^ 2 + ‖x.p + θ • (x.q - qᵢ)‖ ^ 2 := by
  unfold GKEK.Phase.q GKEK.Phase.p
  fun_prop

/-- A strict sublevel point of the defining function lies in the interior of the ellipsoid. -/
private theorem bcfStrictMemInterior (qᵢ : GKEK.Pos d) (θ r : ℝ) {x : GKEK.Phase d}
    (hx : ‖x.q - qᵢ‖ ^ 2 + ‖x.p + θ • (x.q - qᵢ)‖ ^ 2 < r ^ 2) :
    x ∈ interior (GKEK.tiltedEllipsoid qᵢ θ r) :=
  interior_maximal (fun _ hy => le_of_lt hy)
    (isOpen_lt (bcfContinuous qᵢ θ) continuous_const) hx

/-- A boundary point lies on the level set of the defining function. -/
private theorem bcfBoundary (qᵢ : GKEK.Pos d) (θ r : ℝ) {z : GKEK.Phase d}
    (hz : z ∈ frontier (GKEK.tiltedEllipsoid qᵢ θ r)) :
    ‖z.q - qᵢ‖ ^ 2 + ‖z.p + θ • (z.q - qᵢ)‖ ^ 2 = r ^ 2 := by
  have hclosed : IsClosed (GKEK.tiltedEllipsoid qᵢ θ r) :=
    isClosed_le (bcfContinuous qᵢ θ) continuous_const
  have hmem : z ∈ GKEK.tiltedEllipsoid qᵢ θ r := by
    have := hz.1
    rwa [hclosed.closure_eq] at this
  refine le_antisymm hmem (not_lt.mp fun hlt => hz.2 (bcfStrictMemInterior qᵢ θ r hlt))

/-- In dimension zero no point of the ellipsoid frontier exists for a positive radius. -/
private theorem bcfOneLe (qᵢ : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) {z : GKEK.Phase d}
    (hz : z ∈ frontier (GKEK.tiltedEllipsoid qᵢ θ r)) : 1 ≤ d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  have hb := bcfBoundary qᵢ θ r hz
  have h1 : ‖z.q - qᵢ‖ = 0 := norm_eq_zero.mpr (Subsingleton.elim _ _)
  have h2 : ‖z.p + θ • (z.q - qᵢ)‖ = 0 := norm_eq_zero.mpr (Subsingleton.elim _ _)
  rw [h1, h2] at hb
  nlinarith

/-- Ball volume scaling in dimension `d ≥ 1`. -/
private theorem bcfBallVolume (hd : 1 ≤ d) (ai ρ : ℝ) (hai : 0 ≤ ai) (hρ : 0 ≤ ρ) :
    volume (Metric.ball (0 : GKEK.Pos d) (ai * ρ)) =
      ENNReal.ofReal ai ^ d * volume (Metric.ball (0 : GKEK.Pos d) ρ) := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (GKEK.Pos d) := inferInstance
  rw [Measure.addHaar_ball _ _ (by positivity), Measure.addHaar_ball _ _ hρ,
    finrank_euclideanSpace_fin, ← ENNReal.ofReal_pow hai, mul_pow,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- Norm and inner-product bounds for `δq = ℓ²σ zp - ℓ³ξ` at a characteristic point. -/
private theorem bcfDeltaBounds (a zp ξ : GKEK.Pos d) (θ r ℓ σ : ℝ) (hθ : 0 < θ) (hr : 0 < r)
    (hzp : zp = -θ • a) (ha : ‖a‖ = r) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hξ : ‖ξ‖ ≤ 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ‖(ℓ ^ 2 * σ) • zp - ℓ ^ 3 • ξ‖ ≤ ℓ ^ 2 * (θ * r + 1) := by
  have hzn : ‖zp‖ = θ * r := by
    rw [hzp, norm_smul, norm_neg, ha, Real.norm_of_nonneg hθ.le]
  calc ‖(ℓ ^ 2 * σ) • zp - ℓ ^ 3 • ξ‖ ≤ ‖(ℓ ^ 2 * σ) • zp‖ + ‖ℓ ^ 3 • ξ‖ := norm_sub_le _ _
    _ = ℓ ^ 2 * σ * (θ * r) + ℓ ^ 3 * ‖ξ‖ := by
        rw [norm_smul, norm_smul, hzn, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
    _ ≤ ℓ ^ 2 * (θ * r + 1) := by
        have h1 : ℓ ^ 2 * σ * (θ * r) ≤ ℓ ^ 2 * (θ * r) := by
          have : 0 ≤ ℓ ^ 2 * (θ * r) := by positivity
          nlinarith
        have h2 : ℓ ^ 3 * ‖ξ‖ ≤ ℓ ^ 2 * 1 := by
          have : ℓ ^ 3 ≤ ℓ ^ 2 := by nlinarith [sq_nonneg ℓ]
          nlinarith [norm_nonneg ξ]
        nlinarith

/-- The inner product of `a` with `δq` at a characteristic point. -/
private theorem bcfInnerDelta (a zp ξ : GKEK.Pos d) (θ r ℓ σ : ℝ)
    (hzp : zp = -θ • a) (ha : ‖a‖ = r) :
    inner ℝ a ((ℓ ^ 2 * σ) • zp - ℓ ^ 3 • ξ) = -(θ * r ^ 2 * ℓ ^ 2 * σ) - ℓ ^ 3 * inner ℝ a ξ := by
  rw [inner_sub_right, inner_smul_right, inner_smul_right, hzp, inner_smul_right,
    real_inner_self_eq_norm_sq, ha]
  ring

/-- The core estimate at a characteristic point: the divided negative term dominates. -/
private theorem bcfCore (a zp ξ η : GKEK.Pos d) (θ r ℓ σ : ℝ) (hθ : 0 < θ) (hr : 0 < r)
    (hzp : zp = -θ • a) (ha : ‖a‖ = r) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hσ : 1 / 200 ≤ σ)
    (hξ : ‖ξ‖ ≤ 1) (hη1 : ‖η‖ ≤ 1) (hη : ‖η‖ ^ 2 ≤ θ * r ^ 2 / 400) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsmall : ℓ * (2 * r + 2 * θ * (θ * r + 1) + (1 + θ ^ 2) * (θ * r + 1) ^ 2) ≤
      θ * r ^ 2 / 400) :
    2 * inner ℝ a ((ℓ ^ 2 * σ) • zp - ℓ ^ 3 • ξ) + ℓ ^ 2 * ‖η‖ ^ 2 +
      2 * θ * ℓ * inner ℝ η ((ℓ ^ 2 * σ) • zp - ℓ ^ 3 • ξ) +
      (1 + θ ^ 2) * ‖(ℓ ^ 2 * σ) • zp - ℓ ^ 3 • ξ‖ ^ 2 < 0 := by
  set δ : GKEK.Pos d := (ℓ ^ 2 * σ) • zp - ℓ ^ 3 • ξ with hδ
  have hδn : ‖δ‖ ≤ ℓ ^ 2 * (θ * r + 1) :=
    bcfDeltaBounds a zp ξ θ r ℓ σ hθ hr hzp ha hσ0 hσ1 hξ hℓ hℓ1
  have hin : inner ℝ a δ = -(θ * r ^ 2 * ℓ ^ 2 * σ) - ℓ ^ 3 * inner ℝ a ξ :=
    bcfInnerDelta a zp ξ θ r ℓ σ hzp ha
  have haξ : |inner ℝ a ξ| ≤ r := by
    calc |inner ℝ a ξ| ≤ ‖a‖ * ‖ξ‖ := abs_real_inner_le_norm a ξ
      _ ≤ r * 1 := by rw [ha]; exact mul_le_mul_of_nonneg_left hξ hr.le
      _ = r := mul_one r
  have hηδ : |inner ℝ η δ| ≤ ℓ ^ 2 * (θ * r + 1) := by
    calc |inner ℝ η δ| ≤ ‖η‖ * ‖δ‖ := abs_real_inner_le_norm η δ
      _ ≤ 1 * (ℓ ^ 2 * (θ * r + 1)) := mul_le_mul hη1 hδn (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hδ2 : ‖δ‖ ^ 2 ≤ (ℓ ^ 2 * (θ * r + 1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hδn 2
  set C₁ : ℝ := θ * r + 1 with hC₁
  have hC₁pos : 0 < C₁ := by positivity
  have hℓ2 : 0 ≤ ℓ ^ 2 := by positivity
  have hℓ3 : 0 ≤ ℓ ^ 3 := by positivity
  have hℓ4 : ℓ ^ 4 ≤ ℓ ^ 3 := by nlinarith [pow_nonneg hℓ.le 3]
  -- bound each term
  have t1 : 2 * inner ℝ a δ ≤ -2 * (θ * r ^ 2) * ℓ ^ 2 * σ + 2 * ℓ ^ 3 * r := by
    rw [hin]
    have := (abs_le.mp haξ).1
    nlinarith
  have t3 : 2 * θ * ℓ * inner ℝ η δ ≤ 2 * θ * C₁ * ℓ ^ 3 := by
    have := (abs_le.mp hηδ).2
    have h0 : 0 ≤ 2 * θ * ℓ := by positivity
    calc 2 * θ * ℓ * inner ℝ η δ ≤ 2 * θ * ℓ * (ℓ ^ 2 * C₁) := mul_le_mul_of_nonneg_left this h0
      _ = 2 * θ * C₁ * ℓ ^ 3 := by ring
  have t4 : (1 + θ ^ 2) * ‖δ‖ ^ 2 ≤ (1 + θ ^ 2) * C₁ ^ 2 * ℓ ^ 3 := by
    have h0 : 0 ≤ 1 + θ ^ 2 := by positivity
    calc (1 + θ ^ 2) * ‖δ‖ ^ 2 ≤ (1 + θ ^ 2) * (ℓ ^ 2 * C₁) ^ 2 := mul_le_mul_of_nonneg_left hδ2 h0
      _ = (1 + θ ^ 2) * C₁ ^ 2 * ℓ ^ 4 := by ring
      _ ≤ (1 + θ ^ 2) * C₁ ^ 2 * ℓ ^ 3 := by
          exact mul_le_mul_of_nonneg_left hℓ4 (by positivity)
  set K : ℝ := 2 * r + 2 * θ * C₁ + (1 + θ ^ 2) * C₁ ^ 2 with hK
  have hc : 0 < θ * r ^ 2 / 400 := by positivity
  have hneg : -2 * (θ * r ^ 2) * σ + ‖η‖ ^ 2 ≤ -3 * (θ * r ^ 2 / 400) := by
    nlinarith [mul_pos hθ (pow_pos hr 2)]
  have hK3 : ℓ ^ 3 * K ≤ ℓ ^ 2 * (θ * r ^ 2 / 400) := by
    have := mul_le_mul_of_nonneg_left hsmall hℓ2
    calc ℓ ^ 3 * K = ℓ ^ 2 * (ℓ * K) := by ring
      _ ≤ ℓ ^ 2 * (θ * r ^ 2 / 400) := this
  have hℓ2pos : 0 < ℓ ^ 2 := by positivity
  have hmain : ℓ ^ 2 * (-2 * (θ * r ^ 2) * σ + ‖η‖ ^ 2) ≤ ℓ ^ 2 * (-3 * (θ * r ^ 2 / 400)) :=
    mul_le_mul_of_nonneg_left hneg hℓ2
  have hK3' : ℓ ^ 3 * (2 * r + 2 * θ * C₁ + (1 + θ ^ 2) * C₁ ^ 2) ≤
      ℓ ^ 2 * (θ * r ^ 2 / 400) := hK3
  have hpos : 0 < ℓ ^ 2 * (θ * r ^ 2 / 400) := by positivity
  linarith

end Helpers

/-- Characteristic fraction from the inward term (the characteristic boundary fraction). At a
characteristic boundary point `z` of the tilted ellipsoid (`p̂ = z.p + θᵢ(z.q - qᵢ) = 0`), with
`r_* = 1/20` and `aᵢ = min (1/2) (√θᵢ rᵢ)`: the momentum ball of radius `aᵢ r_*` has `aᵢ^d` times
the volume of the ball of radius `r_*`, and for all sufficiently small `ℓ`, every scaled
past-cylinder point `(τ, ξ, η)` with `2r_*² ≤ -τ < 3r_*²`, `|ξ| < r_*³`, `|η| < aᵢ r_*` is mapped
into the interior of the ellipsoid, while the divided expansion has the negative term at most
`-4θᵢrᵢ²r_*²` and the positive term at most `θᵢrᵢ²r_*²`. -/
theorem boundaryCharacteristicFraction {d : ℕ} (qᵢ : GKEK.Pos d) (θᵢ rᵢ : ℝ) (hθ : 0 < θᵢ)
    (hrᵢ : 0 < rᵢ) (z : GKEK.Phase d)
    (hzboundary : z ∈ frontier (GKEK.tiltedEllipsoid qᵢ θᵢ rᵢ))
    (hzchar : z.p + θᵢ • (z.q - qᵢ) = 0) :
    let rstar : ℝ := 1 / 20
    let ai : ℝ := min (1 / 2) (Real.sqrt θᵢ * rᵢ)
    0 < ai ∧ ai ≤ 1 / 2 ∧
      volume (Metric.ball (0 : GKEK.Pos d) (ai * rstar)) =
        ENNReal.ofReal ai ^ d * volume (Metric.ball (0 : GKEK.Pos d) rstar) ∧
      ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ₀ → ∀ τ : ℝ, 2 * rstar ^ 2 ≤ -τ →
        -τ < 3 * rstar ^ 2 → ∀ ξ : GKEK.Pos d, ‖ξ‖ < rstar ^ 3 → ∀ η : GKEK.Pos d,
          ‖η‖ < ai * rstar →
            GKEK.Phase.mk (z.q - (ℓ ^ 2 * τ) • z.p - ℓ ^ 3 • ξ) (z.p + ℓ • η) ∈
                interior (GKEK.tiltedEllipsoid qᵢ θᵢ rᵢ) ∧
              ‖η‖ ^ 2 - 4 * θᵢ * rᵢ ^ 2 * rstar ^ 2 ≤ -3 * θᵢ * rᵢ ^ 2 * rstar ^ 2 := by
  intro rstar ai
  have hrs : rstar = 1 / 20 := rfl
  have hbd := bcfBoundary qᵢ θᵢ rᵢ hzboundary
  have hd : 1 ≤ d := bcfOneLe qᵢ θᵢ rᵢ hrᵢ hzboundary
  have hai0 : 0 < ai := lt_min (by norm_num) (by positivity)
  have hai2 : ai ^ 2 ≤ θᵢ * rᵢ ^ 2 := by
    have h1 : ai ≤ Real.sqrt θᵢ * rᵢ := min_le_right _ _
    calc ai ^ 2 ≤ (Real.sqrt θᵢ * rᵢ) ^ 2 := pow_le_pow_left₀ hai0.le h1 2
      _ = θᵢ * rᵢ ^ 2 := by rw [mul_pow, Real.sq_sqrt hθ.le]
  have hai1 : ai ≤ 1 / 2 := min_le_left _ _
  refine ⟨hai0, hai1, bcfBallVolume hd ai rstar hai0.le (by rw [hrs]; norm_num), ?_⟩
  -- the point `a = z.q - qᵢ` and the identities at a characteristic point
  have hzp : z.p = -θᵢ • (z.q - qᵢ) := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hzchar
  have ha : ‖z.q - qᵢ‖ = rᵢ := by
    rw [hzchar, norm_zero] at hbd
    have : ‖z.q - qᵢ‖ ^ 2 = rᵢ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hrᵢ.le).mp this
  set C₁ : ℝ := θᵢ * rᵢ + 1 with hC₁
  set K : ℝ := 2 * rᵢ + 2 * θᵢ * C₁ + (1 + θᵢ ^ 2) * C₁ ^ 2 with hK
  have hKpos : 0 < K + 1 := by positivity
  refine ⟨min 1 (θᵢ * rᵢ ^ 2 / 400 / (K + 1)), lt_min one_pos (by positivity), ?_⟩
  intro ℓ hℓ hℓ0 τ hτ1 hτ2 ξ hξ η hη
  have hℓ1 : ℓ ≤ 1 := (lt_of_lt_of_le hℓ0 (min_le_left _ _)).le
  have hℓ2 : ℓ < θᵢ * rᵢ ^ 2 / 400 / (K + 1) := lt_of_lt_of_le hℓ0 (min_le_right _ _)
  have hsmall : ℓ * K ≤ θᵢ * rᵢ ^ 2 / 400 := by
    have := (lt_div_iff₀ hKpos).mp hℓ2
    nlinarith
  have hη2 : ‖η‖ ^ 2 ≤ θᵢ * rᵢ ^ 2 / 400 := by
    have h1 : ‖η‖ < ai * rstar := hη
    have h2 : ‖η‖ ^ 2 ≤ (ai * rstar) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    rw [mul_pow, hrs] at h2
    nlinarith
  have hη1 : ‖η‖ ≤ 1 := by
    have : ‖η‖ < ai * rstar := hη
    rw [hrs] at this
    linarith
  have hξ1 : ‖ξ‖ ≤ 1 := by
    have : ‖ξ‖ < rstar ^ 3 := hξ
    rw [hrs] at this
    norm_num at this
    linarith
  rw [hrs] at hτ1 hτ2
  have hcore := bcfCore (z.q - qᵢ) z.p ξ η θᵢ rᵢ ℓ (-τ) hθ hrᵢ hzp ha (by linarith) (by linarith)
    (by linarith) hξ1 hη1 hη2 hℓ hℓ1 hsmall
  have hexp := Capacity.kineticRegularityEllipsoidExpansion hd qᵢ 0 z.q z.p ξ η θᵢ rᵢ ℓ (-τ) hθ
    hrᵢ hℓ (by linarith) hbd ((ℓ ^ 2 * -τ) • z.p - ℓ ^ 3 • ξ) rfl
  simp only [hzchar, inner_zero_left, mul_zero, zero_add, smul_zero, add_zero] at hexp
  refine ⟨bcfStrictMemInterior qᵢ θᵢ rᵢ ?_, ?_⟩
  · have hq : z.q - (ℓ ^ 2 * τ) • z.p - ℓ ^ 3 • ξ =
        z.q + ((ℓ ^ 2 * -τ) • z.p - ℓ ^ 3 • ξ) := by
      rw [mul_neg, neg_smul]; abel
    change ‖(z.q - (ℓ ^ 2 * τ) • z.p - ℓ ^ 3 • ξ) - qᵢ‖ ^ 2 +
        ‖(z.p + ℓ • η) + θᵢ • ((z.q - (ℓ ^ 2 * τ) • z.p - ℓ ^ 3 • ξ) - qᵢ)‖ ^ 2 < rᵢ ^ 2
    rw [hq]
    linarith
  · rw [hrs]; nlinarith

end GKEK.Internal.Regularity

end
