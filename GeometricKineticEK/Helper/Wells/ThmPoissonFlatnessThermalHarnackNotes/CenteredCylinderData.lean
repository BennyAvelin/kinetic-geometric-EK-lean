/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders

/-! # Geometry of centered cylinders for the thermal Harnack note -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Wells

private def poissonHarnackCenteredPhaseBall {d : ℕ} (r : ℝ) : Set (GKEK.Phase d) :=
  {x | ‖x.q‖ < r ^ 3 ∧ ‖x.p‖ < r}

private theorem poissonHarnackCenteredOpenCylinder_eq_prod {d : ℕ}
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d)) =
      (Set.Ioo (t - r ^ 2) t : Set ℝ) ×ˢ poissonHarnackCenteredPhaseBall r := by
  ext z
  dsimp [GKEK.kineticOpenCylinder, poissonHarnackCenteredPhaseBall,
    GKEK.Phase.q, GKEK.Phase.p]
  simp only [sub_zero, smul_zero]
  constructor
  · rintro ⟨ht₁, ht₂, hq, hp⟩
    exact ⟨⟨ht₁, ht₂⟩, hq, hp⟩
  · rintro ⟨⟨ht₁, ht₂⟩, hq, hp⟩
    exact ⟨ht₁, ht₂, hq, hp⟩

private theorem poissonHarnackCenteredCylinder_eq_prod {d : ℕ}
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    GKEK.kineticCylinder r hr (t, (0 : GKEK.Phase d)) =
      (Set.Ioc (t - r ^ 2) t : Set ℝ) ×ˢ poissonHarnackCenteredPhaseBall r := by
  ext z
  dsimp [GKEK.kineticCylinder, poissonHarnackCenteredPhaseBall,
    GKEK.Phase.q, GKEK.Phase.p]
  simp only [sub_zero, smul_zero]
  constructor
  · rintro ⟨ht₁, ht₂, hq, hp⟩
    exact ⟨⟨ht₁, ht₂⟩, hq, hp⟩
  · rintro ⟨⟨ht₁, ht₂⟩, hq, hp⟩
    exact ⟨ht₁, ht₂, hq, hp⟩

private theorem poissonHarnackCenteredCylinderOpen {d : ℕ}
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    IsOpen (GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d))) := by
  have hqcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hsets : IsOpen
      ({z : ℝ × GKEK.Phase d | t - r ^ 2 < z.1} ∩
        ({z | z.1 < t} ∩
          ({z | ‖z.2.q‖ < r ^ 3} ∩ {z | ‖z.2.p‖ < r}))) := by
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (continuous_norm.comp hqcont) continuous_const).inter
          (isOpen_lt (continuous_norm.comp hpcont) continuous_const)))
  convert hsets using 1
  ext z
  simp [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p]

private theorem poissonHarnackPhaseNorm_le_components {d : ℕ}
    (x : GKEK.Phase d) : ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  have hsq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
  have hq : 0 ≤ ‖x.q‖ := norm_nonneg _
  have hp : 0 ≤ ‖x.p‖ := norm_nonneg _
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - (‖x.q‖ + ‖x.p‖)), mul_nonneg hq hp]

private theorem poissonHarnackCenteredCylinderBounded {d : ℕ}
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    Bornology.IsBounded (GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d))) := by
  let z₀ : ℝ × GKEK.Phase d := (t, 0)
  rw [Metric.isBounded_iff_subset_closedBall z₀]
  let K : ℝ := r ^ 2 + r ^ 3 + r + 1
  refine ⟨K, ?_⟩
  intro z hz
  have hz' : t - r ^ 2 < z.1 ∧ z.1 < t ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [z₀, GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p] using hz
  rcases hz' with ⟨htlo, hthi, hq, hp⟩
  have htime : ‖z.1 - t‖ ≤ r ^ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hphase : ‖z.2‖ ≤ r ^ 3 + r := by
    calc
      ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := poissonHarnackPhaseNorm_le_components z.2
      _ ≤ r ^ 3 + r := add_le_add hq.le hp.le
  have hnorm : ‖z - z₀‖ ≤ K := by
    rw [norm_prod_le_iff]
    constructor
    · simpa [z₀] using htime.trans (by
        dsimp [K]
        nlinarith [sq_nonneg r, pow_nonneg hr.le 3])
    · simpa [z₀] using hphase.trans (by
        dsimp [K]
        nlinarith [sq_nonneg r])
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hnorm

/-- The thermal harnack notes step in the proof of Theorem (thm:poisson-flatness); the
centered-cylinder formulas follow. -/
theorem poisson_harnack_centered_cylinder_data {d : ℕ}
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    let O := GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d))
    let A := GKEK.kineticCylinder r hr (t, (0 : GKEK.Phase d))
    IsOpen O ∧ Bornology.IsBounded O ∧ 0 < volume O ∧
      volume (Prod.fst '' O) ≤ ENNReal.ofReal (r ^ 2) ∧
      volume.restrict A = volume.restrict O := by
  let O : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d))
  let A : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r hr (t, (0 : GKEK.Phase d))
  let V : Set (GKEK.Phase d) := poissonHarnackCenteredPhaseBall r
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hOeq : O = Set.Ioo (t - r ^ 2) t ×ˢ V := by
    simpa [O, V] using poissonHarnackCenteredOpenCylinder_eq_prod r hr t
  have hAeq : A = Set.Ioc (t - r ^ 2) t ×ˢ V := by
    simpa [A, V] using poissonHarnackCenteredCylinder_eq_prod r hr t
  have hOpen : IsOpen O := by
    simpa [O] using poissonHarnackCenteredCylinderOpen r hr t
  have hBounded : Bornology.IsBounded O := by
    simpa [O] using poissonHarnackCenteredCylinderBounded r hr t
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hmid : (t - r ^ 2 / 2, (0 : GKEK.Phase d)) ∈ O := by
    have htime₁ : t - r ^ 2 < t - r ^ 2 / 2 := by linarith
    have htime₂ : t - r ^ 2 / 2 < t := by linarith
    have hr3 : 0 < r ^ 3 := pow_pos hr 3
    simp [O, GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
      htime₁, htime₂, hr3, hr]
  have hvolume : 0 < volume O := hOpen.measure_pos volume ⟨_, hmid⟩
  have hproj : Prod.fst '' O ⊆ Set.Ioo (t - r ^ 2) t := by
    intro s hs
    rcases hs with ⟨z, hz, rfl⟩
    have hz' : t - r ^ 2 < z.1 ∧ z.1 < t ∧
        ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
      simpa [O, GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p] using hz
    exact ⟨hz'.1, hz'.2.1⟩
  have htime : volume (Prod.fst '' O) ≤ ENNReal.ofReal (r ^ 2) := by
    calc
      volume (Prod.fst '' O) ≤ volume (Set.Ioo (t - r ^ 2) t) := measure_mono hproj
      _ = ENNReal.ofReal (r ^ 2) := by
        rw [Real.volume_Ioo]
        congr 1
        ring
  have hrestrict : volume.restrict A = volume.restrict O := by
    apply Measure.restrict_congr_set
    rw [Measure.volume_eq_prod]
    simpa only [hAeq, hOeq] using
      (Measure.set_prod_ae_eq
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure (GKEK.Phase d)))
        ((Ioo_ae_eq_Ioc : Set.Ioo (t - r ^ 2) (t : ℝ) =ᵐ[volume]
          Set.Ioc (t - r ^ 2) t).symm)
        (Filter.Eventually.of_forall (fun _ => Iff.rfl) :
          V =ᵐ[(volume : Measure (GKEK.Phase d))] V))
  exact ⟨hOpen, hBounded, hvolume, htime, hrestrict⟩

end GKEK.Internal.Wells

end
