/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders

/-!
# Nested cylinders for the Euclidean Hölder argument
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace GKEK.Internal.Regularity

private def cylinderNestingRadius (j : ℕ) : ℝ :=
  (1 : ℝ) / (2 * (40 : ℝ) ^ j)

private theorem cylinderNestingRadius_tendsto :
    Tendsto cylinderNestingRadius atTop (𝓝 0) := by
  have hpow : Tendsto (fun j : ℕ => (1 / 40 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : cylinderNestingRadius = fun j : ℕ => (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j := by
    funext j
    dsimp [cylinderNestingRadius]
    rw [div_pow]
    norm_num
    field_simp
  rw [heq]
  simpa using tendsto_const_nhds.mul hpow

private theorem cylinderNestingRadius_bracket (T : ℝ) (hT : 0 < T)
    (hT0 : T ≤ 1 / 2) :
    ∃ j : ℕ, cylinderNestingRadius (j + 1) < T ∧ T ≤ cylinderNestingRadius j := by
  have hEventually : ∀ᶠ n : ℕ in atTop, cylinderNestingRadius n < T :=
    cylinderNestingRadius_tendsto.eventually (Iio_mem_nhds hT)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  have hex : ∃ n : ℕ, cylinderNestingRadius n < T := ⟨N, hN N le_rfl⟩
  let n : ℕ := Nat.find hex
  have hn : cylinderNestingRadius n < T := Nat.find_spec hex
  have hnpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0] at hn
    have hzero : cylinderNestingRadius 0 = 1 / 2 := by
      norm_num [cylinderNestingRadius]
    rw [hzero] at hn
    linarith [hT0]
  have hprev : ¬ cylinderNestingRadius (n - 1) < T :=
    Nat.find_min hex (by omega)
  refine ⟨n - 1, ?_, ?_⟩
  · have hidx : n - 1 + 1 = n := by omega
    rw [hidx]
    exact hn
  · exact le_of_not_gt hprev

/-- The cylinder nesting step in the proof of the Hölder regularity of kinetic weak solutions: small
backward cylinders eventually fit inside a fixed larger cylinder, and an ordered Euclidean-near pair
fits inside the appropriate intermediate cylinder. -/
theorem cylinderNesting {d : ℕ} :
    let ρ : ℕ → ℝ := fun j => (1 : ℝ) / (2 * (40 : ℝ) ^ j)
    let Q₁ : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
    (∀ z₀, z₀ ∈ Q₁ → ∀ j : ℕ, ∀ z,
      z ∈ GKEK.kineticCylinder (d := d) (ρ j / 2) (by positivity) z₀ →
      ∃ i₀ : ℕ, ∀ i ≥ i₀,
        GKEK.kineticCylinder (d := d) (ρ i) (by positivity) z ⊆
          GKEK.kineticCylinder (d := d) (ρ j) (by positivity) z₀) ∧
    (∀ z₁ z₂, z₁ ∈ Q₁ → z₂ ∈ Q₁ → z₁.1 ≤ z₂.1 → ∀ s : ℝ,
      s = Real.sqrt ((z₁.1 - z₂.1) ^ 2 +
        ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) →
      0 < s → s ≤ 1 / 192 →
      ∃ j : ℕ,
        ρ (j + 1) < 2 * Real.rpow (3 * s) (1 / 3 : ℝ) ∧
        2 * Real.rpow (3 * s) (1 / 3 : ℝ) ≤ ρ j ∧
        z₁ ∈ GKEK.kineticCylinder (d := d) (ρ j / 2) (by positivity) z₂) := by
  let ρ : ℕ → ℝ := fun j => (1 : ℝ) / (2 * (40 : ℝ) ^ j)
  change
    (∀ z₀, z₀ ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) → ∀ j : ℕ, ∀ z,
      z ∈ GKEK.kineticCylinder (d := d) (ρ j / 2) (by positivity) z₀ →
      ∃ i₀ : ℕ, ∀ i ≥ i₀,
        GKEK.kineticCylinder (d := d) (ρ i) (by positivity) z ⊆
          GKEK.kineticCylinder (d := d) (ρ j) (by positivity) z₀) ∧
    (∀ z₁ z₂,
      z₁ ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) →
      z₂ ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) → z₁.1 ≤ z₂.1 → ∀ s : ℝ,
      s = Real.sqrt ((z₁.1 - z₂.1) ^ 2 +
        ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) →
      0 < s → s ≤ 1 / 192 →
      ∃ j : ℕ,
        ρ (j + 1) < 2 * Real.rpow (3 * s) (1 / 3 : ℝ) ∧
        2 * Real.rpow (3 * s) (1 / 3 : ℝ) ≤ ρ j ∧
        z₁ ∈ GKEK.kineticCylinder (d := d) (ρ j / 2) (by positivity) z₂)
  constructor
  · intro z₀ hz₀ j z hz
    let R : ℝ := ρ j / 2
    let S : ℝ := ρ j
    simp only [GKEK.kineticCylinder, one_pow, zero_sub, GKEK.Phase.q,
      WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero, GKEK.Phase.p, smul_zero,
      WithLp.ofLp_snd, Set.mem_ofPred_eq] at hz₀
    change (z₀.1 - R ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < R ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < R) at hz
    rcases hz with ⟨hzt, hztop, hzq, hzp⟩
    let δt : ℝ := z.1 - (z₀.1 - S ^ 2)
    let δp : ℝ := S - ‖z.2.p - z₀.2.p‖
    let δq : ℝ := S ^ 3 - ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖
    have hS2R : S = 2 * R := by dsimp [S, R]; ring
    have hRpos : 0 < R := by dsimp [R, ρ]; positivity
    have hSgtR : R < S := by rw [hS2R]; linarith
    have hRsq : R ^ 2 < S ^ 2 := by
      have hprod := mul_pos (sub_pos.mpr hSgtR) (by positivity : 0 < S + R)
      nlinarith [hprod]
    have hRcube : R ^ 3 < S ^ 3 := by
      have hprod := mul_pos (sub_pos.mpr hSgtR)
        (by positivity : 0 < S ^ 2 + S * R + R ^ 2)
      nlinarith [hprod]
    let ε : ℝ := min 1 (min δt (min δp (δq / 2)))
    have hδt : 0 < δt := by dsimp [δt]; linarith [hzt, hRsq]
    have hδp : 0 < δp := by dsimp [δp]; linarith [hzp, hSgtR]
    have hδq : 0 < δq := by dsimp [δq]; linarith [hzq, hRcube]
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hεt : ε ≤ δt := by dsimp [ε]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hεp : ε ≤ δp := by
      dsimp [ε]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))
    have hεq : ε ≤ δq / 2 := by
      dsimp [ε]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))
    have hρ : Tendsto ρ atTop (𝓝 0) := by
      change Tendsto cylinderNestingRadius atTop (𝓝 0)
      exact cylinderNestingRadius_tendsto
    have hsmall : ∀ᶠ i : ℕ in atTop, ρ i < ε :=
      hρ.eventually (Iio_mem_nhds hε)
    obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hsmall
    refine ⟨i₀, ?_⟩
    intro i hi w hw
    have hr : 0 < ρ i := by positivity
    have hrε : ρ i < ε := hi₀ i hi
    have hr1 : ρ i < 1 := lt_of_lt_of_le hrε (by dsimp [ε]; exact min_le_left _ _)
    have hrδt : (ρ i) ^ 2 < δt := by
      have hr2 : (ρ i) ^ 2 < ρ i := by
        have hprod := mul_pos hr (sub_pos.mpr hr1)
        nlinarith [hprod]
      exact lt_of_lt_of_le (lt_trans hr2 hrε) hεt
    have hSle : S ≤ 1 := by
      dsimp [S, ρ]
      have h40 : (1 : ℝ) ≤ (40 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (40 : ℝ) ^ j)]
      nlinarith
    have hr2le : (ρ i) ^ 2 ≤ ρ i := by
      have hprod := mul_pos hr (sub_pos.mpr hr1)
      nlinarith [hprod]
    have hqsmall : (ρ i) ^ 3 + (ρ i) ^ 2 * R < δq := by
      have hcube : (ρ i) ^ 3 < ρ i := by
        have hpow : (ρ i) ^ 3 ≤ (ρ i) ^ 2 :=
          by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hr1) (sq_nonneg (ρ i))]
        have hsq : (ρ i) ^ 2 < ρ i := by
          have hprod := mul_pos hr (sub_pos.mpr hr1)
          nlinarith [hprod]
        exact lt_of_le_of_lt hpow hsq
      have hlin : (ρ i) ^ 2 * R < ρ i := by
        have hmul := mul_le_mul_of_nonneg_left hSle (sq_nonneg (ρ i))
        nlinarith [hr2le, hr]
      have htwice : 2 * ρ i < δq := by
        have := lt_of_lt_of_le hrε hεq
        linarith
      nlinarith
    change (z.1 - (ρ i) ^ 2 < w.1 ∧ w.1 ≤ z.1 ∧
      ‖w.2.q - z.2.q - (w.1 - z.1) • z.2.p‖ < (ρ i) ^ 3 ∧
      ‖w.2.p - z.2.p‖ < ρ i) at hw
    change (z₀.1 - S ^ 2 < w.1 ∧ w.1 ≤ z₀.1 ∧
      ‖w.2.q - z₀.2.q - (w.1 - z₀.1) • z₀.2.p‖ < S ^ 3 ∧
      ‖w.2.p - z₀.2.p‖ < S)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hgap : (ρ i) ^ 2 < z.1 - (z₀.1 - S ^ 2) := by
        dsimp [δt] at hrδt ⊢
        exact hrδt
      linarith
    · exact le_trans hw.2.1 hztop
    · have hsplit : w.2.q - z₀.2.q - (w.1 - z₀.1) • z₀.2.p =
          (w.2.q - z.2.q - (w.1 - z.1) • z.2.p) +
            (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) +
            (w.1 - z.1) • (z.2.p - z₀.2.p) := by module
      have htimeAbs : |w.1 - z.1| < (ρ i) ^ 2 := by
        rw [abs_of_nonpos (by linarith [hw.2.1])]
        linarith [hw.1]
      have hthird : ‖(w.1 - z.1) • (z.2.p - z₀.2.p)‖ <
          (ρ i) ^ 2 * R := by
        calc
          ‖(w.1 - z.1) • (z.2.p - z₀.2.p)‖ =
              |w.1 - z.1| * ‖z.2.p - z₀.2.p‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ (ρ i) ^ 2 * ‖z.2.p - z₀.2.p‖ :=
            mul_le_mul_of_nonneg_right htimeAbs.le (norm_nonneg _)
          _ < (ρ i) ^ 2 * R := mul_lt_mul_of_pos_left hzp (pow_pos hr 2)
      calc
        _ = ‖(w.2.q - z.2.q - (w.1 - z.1) • z.2.p) +
              (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) +
              (w.1 - z.1) • (z.2.p - z₀.2.p)‖ := by rw [hsplit]
        _ ≤ ‖w.2.q - z.2.q - (w.1 - z.1) • z.2.p‖ +
              ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ +
              ‖(w.1 - z.1) • (z.2.p - z₀.2.p)‖ := by
                calc
                  _ ≤ ‖w.2.q - z.2.q - (w.1 - z.1) • z.2.p +
                    (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p)‖ +
                    ‖(w.1 - z.1) • (z.2.p - z₀.2.p)‖ := norm_add_le _ _
                  _ ≤ _ := by gcongr; exact norm_add_le _ _
        _ < (ρ i) ^ 3 +
              ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ +
              (ρ i) ^ 2 * R := by
                linarith [hw.2.2.1, hthird]
        _ < S ^ 3 := by dsimp [δq] at hqsmall ⊢; linarith
    · calc
        ‖w.2.p - z₀.2.p‖ ≤ ‖w.2.p - z.2.p‖ + ‖z.2.p - z₀.2.p‖ := by
          rw [show w.2.p - z₀.2.p = (w.2.p - z.2.p) + (z.2.p - z₀.2.p) by abel]
          exact norm_add_le _ _
        _ < ρ i + ‖z.2.p - z₀.2.p‖ := by linarith [hw.2.2.2]
        _ < S := by
          have hrδp : ρ i < δp := lt_of_lt_of_le hrε hεp
          dsimp [δp] at hrδp
          linarith
  · intro z₁ z₂ _hz₁ hz₂ ht s hs hspos hsbound
    simp only [GKEK.kineticCylinder, one_pow, zero_sub, GKEK.Phase.q,
      WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero, GKEK.Phase.p, smul_zero,
      WithLp.ofLp_snd, Set.mem_ofPred_eq] at hz₂
    rcases hz₂ with ⟨_, _, _, hp₂⟩
    let D : ℝ := (z₁.1 - z₂.1) ^ 2 +
      ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hsSq : s ^ 2 = D := by rw [hs, Real.sq_sqrt hD]
    have htSq : (z₁.1 - z₂.1) ^ 2 ≤ s ^ 2 := by
      dsimp [D] at hsSq
      nlinarith [sq_nonneg ‖z₁.2.q - z₂.2.q‖,
        sq_nonneg ‖z₁.2.p - z₂.2.p‖]
    have hqSq : ‖z₁.2.q - z₂.2.q‖ ^ 2 ≤ s ^ 2 := by
      dsimp [D] at hsSq
      nlinarith [sq_nonneg (z₁.1 - z₂.1),
        sq_nonneg ‖z₁.2.p - z₂.2.p‖]
    have hpSq : ‖z₁.2.p - z₂.2.p‖ ^ 2 ≤ s ^ 2 := by
      dsimp [D] at hsSq
      nlinarith [sq_nonneg (z₁.1 - z₂.1),
        sq_nonneg ‖z₁.2.q - z₂.2.q‖]
    have htimeAbs : |z₁.1 - z₂.1| ≤ s := by
      rw [abs_le]
      constructor <;> nlinarith [htSq]
    have hqDist : ‖z₁.2.q - z₂.2.q‖ ≤ s := by
      have hnonneg := norm_nonneg (z₁.2.q - z₂.2.q)
      nlinarith [hqSq]
    have hpDist : ‖z₁.2.p - z₂.2.p‖ ≤ s := by
      have hnonneg := norm_nonneg (z₁.2.p - z₂.2.p)
      nlinarith [hpSq]
    have hdt : z₂.1 - z₁.1 ≤ s := by
      have habs : |z₁.1 - z₂.1| = z₂.1 - z₁.1 := by
        rw [abs_of_nonpos (by linarith [ht])]
        ring
      rw [← habs]
      exact htimeAbs
    have h3s : 0 < 3 * s := by positivity
    let u : ℝ := Real.rpow (3 * s) (1 / 3 : ℝ)
    have huPos : 0 < u := by dsimp [u]; exact Real.rpow_pos_of_pos h3s _
    have huCube : u ^ 3 = 3 * s := by
      dsimp [u]
      simpa using Real.rpow_inv_natCast_pow (le_of_lt h3s) (by norm_num : (3 : ℕ) ≠ 0)
    have huLe : u ≤ 1 / 4 := by
      calc
        u = Real.rpow (3 * s) (1 / 3 : ℝ) := rfl
        _ ≤ Real.rpow ((1 / 4 : ℝ) ^ 3) (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith [hsbound]) (by norm_num)
        _ ≤ 1 / 4 := by
          rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
          exact (Real.rpow_inv_le_iff_of_pos (by positivity) (by norm_num)
            (by norm_num : (0 : ℝ) < 3)).2 (by norm_num)
    have huSqLe : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      have hfac := mul_nonneg (sub_nonneg.mpr huLe) (by positivity : 0 ≤ (1 / 4 : ℝ) + u)
      nlinarith only [hfac]
    have hscale := cylinderNestingRadius_bracket (2 * u)
      (by positivity) (by linarith [huLe])
    obtain ⟨j, hjlow, hjhigh⟩ := hscale
    have hjlow' : ρ (j + 1) < 2 * u := by
      simpa [ρ, cylinderNestingRadius] using hjlow
    have hjhigh' : 2 * u ≤ ρ j := by
      simpa [ρ, cylinderNestingRadius] using hjhigh
    let R : ℝ := ρ j / 2
    have huR : u ≤ R := by dsimp [R]; linarith
    have hu2Lt3 : u ^ 2 < 3 := by norm_num at huSqLe ⊢; linarith
    have hfacS : 0 < u * (3 - u ^ 2) := mul_pos huPos (by linarith [hu2Lt3])
    have hcubeLt : u ^ 3 < 3 * u := by nlinarith only [hfacS]
    have hsLtU : s < u := by linarith [huCube, hcubeLt]
    have hfacT : 0 < u ^ 2 * (3 - u) :=
      mul_pos (sq_pos_of_pos huPos) (by linarith [huLe])
    have hcubeLt2 : u ^ 3 < 3 * u ^ 2 := by nlinarith only [hfacT]
    have hsLtU2 : s < u ^ 2 := by linarith [huCube, hcubeLt2]
    have hu2R2 : u ^ 2 ≤ R ^ 2 := by
      have hfac := mul_nonneg (sub_nonneg.mpr huR) (by positivity : 0 ≤ R + u)
      nlinarith only [hfac]
    have hu3R3 : u ^ 3 ≤ R ^ 3 := by
      have hfac := mul_nonneg (sub_nonneg.mpr huR)
        (by positivity : 0 ≤ R ^ 2 + R * u + u ^ 2)
      nlinarith only [hfac]
    refine ⟨j, hjlow', hjhigh', ?_⟩
    change (z₂.1 - R ^ 2 < z₁.1 ∧ z₁.1 ≤ z₂.1 ∧
      ‖z₁.2.q - z₂.2.q - (z₁.1 - z₂.1) • z₂.2.p‖ < R ^ 3 ∧
      ‖z₁.2.p - z₂.2.p‖ < R)
    refine ⟨?_, ht, ?_, ?_⟩
    · have htimeGap : s < R ^ 2 := lt_of_lt_of_le hsLtU2 hu2R2
      linarith [hdt]
    · have hshear : ‖z₁.2.q - z₂.2.q -
          (z₁.1 - z₂.1) • z₂.2.p‖ ≤ 2 * s := by
        have hp₂le : ‖z₂.2.p‖ ≤ 1 := le_of_lt hp₂
        have hprod : ‖(z₁.1 - z₂.1) • z₂.2.p‖ ≤ s := by
          rw [norm_smul, Real.norm_eq_abs]
          calc
            |z₁.1 - z₂.1| * ‖z₂.2.p‖ ≤ s * ‖z₂.2.p‖ :=
              mul_le_mul_of_nonneg_right htimeAbs (norm_nonneg _)
            _ ≤ s * 1 := mul_le_mul_of_nonneg_left hp₂le hspos.le
            _ = s := by ring
        calc
          _ ≤ ‖z₁.2.q - z₂.2.q‖ +
              ‖(z₁.1 - z₂.1) • z₂.2.p‖ := norm_sub_le _ _
          _ ≤ s + s := add_le_add hqDist hprod
          _ = 2 * s := by ring
      have hshearStrict : 2 * s < R ^ 3 := by linarith [huCube, hu3R3, hspos]
      exact lt_of_le_of_lt hshear hshearStrict
    · exact lt_of_le_of_lt hpDist (lt_of_lt_of_le hsLtU huR)

end GKEK.Internal.Regularity

end
