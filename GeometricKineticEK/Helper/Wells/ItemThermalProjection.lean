/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Uniform projection of a bounded thermal domain
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem phase_norm_le_component_norms {d : ℕ} (x : GKEK.Phase d) :
    ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  have hsq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
  have hq : 0 ≤ ‖x.q‖ := norm_nonneg _
  have hp : 0 ≤ ‖x.p‖ := norm_nonneg _
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  have hmul := mul_nonneg hq hp
  nlinarith [sq_nonneg (‖x‖ - (‖x.q‖ + ‖x.p‖)), hmul]

/-- Item (item:thermal-projection): one compact subset of `D` contains every physical phase point of
`Q`, uniformly over centers in `K`, both signs, and all sufficiently small positive temperatures. -/
theorem thermal_projection {d : ℕ} (K D : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ D) (hD : IsOpen D) (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ) :
    ∃ K' : Set (GKEK.Phase d), IsCompact K' ∧ K' ⊆ D ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∃ hε₁_le : ε₁ ≤ 1, ∀ x₀ ∈ K, ∀ σ : ℝ, ∀ hσ : σ = 1 ∨ σ = -1,
        ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hεsmall : ε ≤ ε₁, ∀ z ∈ Q,
          (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε
            (le_trans hεsmall hε₁_le) z).2 ∈ K' := by
  have _hQopen : IsOpen Q := hQ_open
  have _hℓpos : 0 < ℓ := hℓ
  have _hQtime : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ := hQ_time
  obtain ⟨rhoD, hrhoD, hrhoD_sub⟩ := hK.exists_cthickening_subset_open hD hKD
  obtain ⟨rhoC, hrhoC, hrhoC_compact⟩ := hK.exists_isCompact_cthickening
  let rho : ℝ := min rhoD rhoC
  have hrho : 0 < rho := lt_min hrhoD hrhoC
  let K' : Set (GKEK.Phase d) := Metric.cthickening rho K
  have hK'_compact : IsCompact K' := by
    apply hrhoC_compact.of_isClosed_subset Metric.isClosed_cthickening
    exact Metric.cthickening_mono (min_le_right rhoD rhoC) K
  have hK'_sub : K' ⊆ D := by
    exact (Metric.cthickening_mono (min_le_left rhoD rhoC) K).trans hrhoD_sub
  have hQtime_bounded : Bornology.IsBounded (Prod.fst '' Q) :=
    hQ_bounded.image_fst
  have hQphase_bounded : Bornology.IsBounded (Prod.snd '' Q) :=
    hQ_bounded.image_snd
  obtain ⟨Rt, hRtpos, hQtime_ball⟩ := hQtime_bounded.subset_ball_lt 0 (0 : ℝ)
  obtain ⟨Rx, hRxpos, hQphase_ball⟩ :=
    hQphase_bounded.subset_ball_lt 0 (0 : GKEK.Phase d)
  let R : ℝ := max Rt Rx
  have hRpos : 0 < R := lt_of_lt_of_le hRtpos (le_max_left _ _)
  obtain ⟨R₀, hR₀pos, hK_ball⟩ := hK.isBounded.subset_ball_lt 0 (0 : GKEK.Phase d)
  let ε₁ : ℝ := min 1 (rho / (R * (R₀ + 2)))
  have hε₁ : 0 < ε₁ := by
    dsimp [ε₁]
    positivity
  have hε₁_le : ε₁ ≤ 1 := min_le_left _ _
  refine ⟨K', hK'_compact, hK'_sub, ε₁, hε₁, hε₁_le, ?_⟩
  intro x₀ hx₀ σ hσ ε hε hεsmall z hz
  have hεle1 : ε ≤ 1 := le_trans hεsmall hε₁_le
  have hεbound : ε ≤ rho / (R * (R₀ + 2)) :=
    le_trans hεsmall (min_le_right _ _)
  have hx₀norm : ‖x₀‖ < R₀ := by
    have hxball := hK_ball hx₀
    simpa [Metric.mem_ball, dist_eq_norm] using hxball
  have hx₀p : ‖x₀.p‖ ≤ R₀ :=
    (WithLp.norm_snd_le (α := GKEK.Pos d) (β := GKEK.Pos d) x₀).trans hx₀norm.le
  have hzt0 := hQtime_ball ⟨z, hz, rfl⟩
  have hzx0 := hQphase_ball ⟨z, hz, rfl⟩
  have hzt : |z.1| < R := by
    calc
      |z.1| = ‖z.1‖ := (Real.norm_eq_abs _).symm
      _ < Rt := by simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hzt0
      _ ≤ R := le_max_left _ _
  have hzx : ‖z.2‖ < R := by
    have hzx0' : ‖z.2‖ < Rx := by
      simpa [Metric.mem_ball, dist_eq_norm] using hzx0
    exact hzx0'.trans_le (le_max_right _ _)
  have hzq : ‖z.2.q‖ < R :=
    (WithLp.norm_fst_le (α := GKEK.Pos d) (β := GKEK.Pos d) z.2).trans_lt hzx
  have hzp : ‖z.2.p‖ < R :=
    (WithLp.norm_snd_le (α := GKEK.Pos d) (β := GKEK.Pos d) z.2).trans_lt hzx
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε
    (le_trans hεsmall hε₁_le)
  let y : GKEK.Phase d := (Φ z).2
  have hyq : y.q - x₀.q = (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q := by
    dsimp [y, Φ, GKEK.Internal.Wells.thermalRescaling]
    simp [GKEK.Phase.q, GKEK.Phase.mk]
    abel
  have hyp : y.p - x₀.p = ε • z.2.p := by
    dsimp [y, Φ, GKEK.Internal.Wells.thermalRescaling]
    simp [GKEK.Phase.p, GKEK.Phase.mk]
  have hqbound : ‖y.q - x₀.q‖ ≤ ε * R * (R₀ + 1) := by
    rw [hyq]
    rcases hσ with hσ | hσ <;> subst σ
    · simp only [one_mul]
      calc
        ‖(ε * z.1) • x₀.p + (ε ^ 2) • z.2.q‖ ≤
            ‖(ε * z.1) • x₀.p‖ + ‖(ε ^ 2) • z.2.q‖ := norm_add_le _ _
        _ = (ε * |z.1|) * ‖x₀.p‖ + ε ^ 2 * ‖z.2.q‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        _ ≤ ε * R * R₀ + ε ^ 2 * R := by
          gcongr
        _ ≤ ε * R * (R₀ + 1) := by
          have heps2 : ε ^ 2 ≤ ε := by
            nlinarith [mul_nonneg (le_of_lt hε) (sub_nonneg.mpr hεle1)]
          nlinarith
    · simp only [neg_one_mul]
      calc
        ‖(-ε * z.1) • x₀.p + (-ε ^ 2) • z.2.q‖ ≤
            ‖(-ε * z.1) • x₀.p‖ + ‖(-ε ^ 2) • z.2.q‖ := norm_add_le _ _
        _ = (ε * |z.1|) * ‖x₀.p‖ + ε ^ 2 * ‖z.2.q‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        _ ≤ ε * R * R₀ + ε ^ 2 * R := by
          gcongr
        _ ≤ ε * R * (R₀ + 1) := by
          have heps2 : ε ^ 2 ≤ ε := by
            nlinarith [mul_nonneg (le_of_lt hε) (sub_nonneg.mpr hεle1)]
          nlinarith
  have hpbound : ‖y.p - x₀.p‖ ≤ ε * R := by
    rw [hyp]
    calc
      ‖ε • z.2.p‖ = ε * ‖z.2.p‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      _ ≤ ε * R := by gcongr
  have hdist : dist y x₀ ≤ rho := by
    have hsum : ‖y.q - x₀.q‖ + ‖y.p - x₀.p‖ ≤ ε * R * (R₀ + 2) := by
      calc
        _ ≤ ε * R * (R₀ + 1) + ε * R := add_le_add hqbound hpbound
        _ = ε * R * (R₀ + 2) := by ring
    have hsumrho : ε * R * (R₀ + 2) ≤ rho := by
      have hden : 0 < R * (R₀ + 2) := by positivity
      calc
        ε * R * (R₀ + 2) ≤ (rho / (R * (R₀ + 2))) * R * (R₀ + 2) := by
          gcongr
        _ = rho := by field_simp
    calc
      dist y x₀ = ‖y - x₀‖ := by simp [dist_eq_norm]
      _ ≤ ‖(y - x₀).q‖ + ‖(y - x₀).p‖ := phase_norm_le_component_norms (y - x₀)
      _ = ‖y.q - x₀.q‖ + ‖y.p - x₀.p‖ := by rfl
      _ ≤ ε * R * (R₀ + 2) := hsum
      _ ≤ rho := hsumrho
  have hyK' : y ∈ K' := by
    apply Metric.mem_cthickening_of_dist_le y x₀ rho K hx₀
    exact hdist
  exact hyK'

end GKEK.Internal.Wells
