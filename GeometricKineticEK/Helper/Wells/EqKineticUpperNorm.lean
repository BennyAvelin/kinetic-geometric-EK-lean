/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqThermalNorm
public import GeometricKineticEK.Helper.Wells.ItemThermalProjection

/-!
# Phase-volume loss in the thermal L² norm
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem kineticUpperNorm_phase_norm_le_components {d : ℕ}
    (x : GKEK.Phase d) : ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  have hsq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
  have hq : 0 ≤ ‖x.q‖ := norm_nonneg _
  have hp : 0 ≤ ‖x.p‖ := norm_nonneg _
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  have hmul := mul_nonneg hq hp
  nlinarith [sq_nonneg (‖x‖ - (‖x.q‖ + ‖x.p‖)), hmul]

private theorem kineticUpperNorm_time_phase_norm_le {d : ℕ}
    (z : ℝ × GKEK.Phase d) : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  rw [norm_prod_le_iff]
  exact ⟨le_add_of_nonneg_right (norm_nonneg _),
    le_add_of_nonneg_left (norm_nonneg _)⟩

private theorem kineticUpperNorm_unit_cylinder_open {d : ℕ} :
    IsOpen (kineticUpperCylinder (d := d) 1) := by
  change IsOpen {z : ℝ × GKEK.Phase d |
    1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
      ‖z.2.q‖ < (1 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1}
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖(WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1‖)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖(WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2‖)
    fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))

private theorem kineticUpperNorm_unit_cylinder_bounded {d : ℕ} :
    Bornology.IsBounded (kineticUpperCylinder (d := d) 1) := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : ℝ × GKEK.Phase d)).2
  refine ⟨3, ?_⟩
  intro z hz
  change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
    ‖z.2.q‖ < (1 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 at hz
  rcases hz with ⟨htlo, hthi, hq, hp⟩
  have htime : ‖z.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hphase : ‖z.2‖ ≤ 2 := by
    calc
      ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ :=
        kineticUpperNorm_phase_norm_le_components z.2
      _ ≤ 2 := by linarith
  have hpair := kineticUpperNorm_time_phase_norm_le z
  have hnorm : ‖z‖ ≤ 3 := by linarith
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

private theorem kineticUpperNorm_unit_cylinder_time_length {d : ℕ} :
    volume (Prod.fst '' kineticUpperCylinder (d := d) 1) ≤ ENNReal.ofReal 1 := by
  have hsubset : Prod.fst '' kineticUpperCylinder (d := d) 1 ⊆
      Set.Ioo (1 / 8 - (1 : ℝ) ^ 2) (1 / 8) := by
    rintro t ⟨z, hz, rfl⟩
    change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧ _ at hz
    exact ⟨hz.1, hz.2.1⟩
  calc
    volume (Prod.fst '' kineticUpperCylinder (d := d) 1) ≤
        volume (Set.Ioo (1 / 8 - (1 : ℝ) ^ 2) (1 / 8)) := measure_mono hsubset
    _ = ENNReal.ofReal 1 := by rw [Real.volume_Ioo]; norm_num

-- The Lipschitz, friction, and `D₀` openness premises are retained from the source statement;
-- this norm comparison only uses the compact projection data and the boundedness of `D₁`.
set_option linter.unusedVariables false in
/-- Equation (eq:kinetic-upper-norm): the thermal pullback has the source phase-volume loss in its
squared Lebesgue norm. -/
theorem kinetic_upper_norm {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (D₀ D₁ : Set (GKEK.Phase d)) (hD₀_open : IsOpen D₀)
    (hD₁_open : IsOpen D₁) (hD₁_bounded : Bornology.IsBounded D₁)
    (hD₀compact : IsCompact (closure D₀)) (hD₀D₁ : closure D₀ ⊆ D₁) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ hε₁_le : ε₁ ≤ 1,
      ∀ w κ : GKEK.Phase d → ℝ,
        GKEK.EssentiallyBoundedOn volume D₁ w →
        GKEK.EssentiallyBoundedOn volume D₁ κ →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ w x) →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ κ x) →
        GKEK.MomentumSobolevOn D₁ w →
        ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hsmall : ε ≤ ε₁,
          GKEK.WeakNegativeGeneratorEquationOn .adjoint D₁ U γ ε w
            (fun x => -κ x * w x) →
          ∀ x₀ ∈ closure D₀,
            (∫ z in GKEK.Internal.Wells.kineticUpperCylinder 1,
              (w (GKEK.Internal.Wells.thermalRescaling x₀ 1 ε (Or.inl rfl) hε
                (le_trans hsmall hε₁_le) z).2) ^ 2 ∂volume) ≤
              ε ^ (-(3 * (d : ℝ))) * ∫ x in D₁, (w x) ^ 2 ∂volume := by
  have hQopen : IsOpen (kineticUpperCylinder (d := d) 1) :=
    kineticUpperNorm_unit_cylinder_open
  have hQbounded : Bornology.IsBounded (kineticUpperCylinder (d := d) 1) :=
    kineticUpperNorm_unit_cylinder_bounded
  have hQtime : volume (Prod.fst '' kineticUpperCylinder (d := d) 1) ≤
      ENNReal.ofReal 1 := kineticUpperNorm_unit_cylinder_time_length
  obtain ⟨K', hK'compact, hK'D₁, ε₁, hε₁, hε₁_le, hprojection⟩ :=
    thermal_projection (closure D₀) D₁ hD₀compact hD₀D₁ hD₁_open
      (kineticUpperCylinder (d := d) 1) hQopen hQbounded 1 one_pos hQtime
  have hD₁finite : volume D₁ < ∞ := hD₁_bounded.measure_lt_top
  set_option linter.style.haveILetI false in
  haveI instWellsKineticUpperNormFiniteD1 : IsFiniteMeasure (volume.restrict D₁) :=
    (MeasureTheory.isFiniteMeasure_restrict).2 hD₁finite.ne
  refine ⟨ε₁, hε₁, ⟨hε₁_le, ?_⟩⟩
  intro w κ hwBounded hκBounded hwNonneg hκNonneg hwSob ε hε hsmall hEquation x₀ hx₀
  have hwSqInt : Integrable (fun x : GKEK.Phase d => w x ^ 2)
      (volume.restrict D₁) := by
    change MemLp w (⊤ : ℝ≥0∞) (volume.restrict D₁) at hwBounded
    have hwL2 : MemLp w (2 : ℝ≥0∞) (volume.restrict D₁) :=
      hwBounded.mono_exponent (by norm_num)
    simpa [Real.norm_eq_abs, sq_abs] using
      (hwL2.integrable_norm_pow (p := 2) (by norm_num))
  have hK'ae : AEMeasurable w (volume.restrict K') :=
    hwBounded.aestronglyMeasurable.mono_set hK'D₁ |>.aemeasurable
  have hφ : AEMeasurable (fun x : GKEK.Phase d => ENNReal.ofReal (w x ^ 2))
      (volume.restrict K') := by
    have houter : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ 2)) := by fun_prop
    exact houter.comp_aemeasurable hK'ae
  have hε_le : ε ≤ 1 := le_trans hsmall hε₁_le
  let Q := kineticUpperCylinder (d := d) 1
  let F : ℝ × GKEK.Phase d → GKEK.Phase d :=
    fun z => (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hε_le z).2
  have hF : Measurable F := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
      fun_prop
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
      fun_prop
    apply Continuous.measurable
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
      (x₀.q + (1 * ε * z.1) • x₀.p + (1 * ε ^ 2) • z.2.q, x₀.p + ε • z.2.p))
    fun_prop
  have hproj : ∀ z ∈ Q, F z ∈ K' :=
    fun z hz => hprojection x₀ hx₀ 1 (Or.inl rfl) ε hε hsmall z hz
  let c := ENNReal.ofReal ((1 : ℝ) / ε ^ (3 * d : ℕ))
  have hmap : Measure.map F (volume.restrict Q) ≤ c • volume.restrict K' := by
    rw [Measure.le_iff]
    intro s hs
    have hbound := thermal_norm x₀ 1 ε 1 (Or.inl rfl) hε hε_le one_pos
      Q hQopen hQbounded hQtime K' hproj (s.indicator fun _ => (1 : ℝ≥0∞))
      (measurable_const.indicator hs).aemeasurable
    change (∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (F z) ∂(volume.restrict Q)) ≤
      c * (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(volume.restrict K')) at hbound
    rw [lintegral_indicator_const_comp hF hs, lintegral_indicator_const hs,
      one_mul, one_mul] at hbound
    simpa only [Measure.map_apply hF hs, smul_apply, smul_eq_mul] using hbound
  have hwSqIntMap : Integrable (fun x : GKEK.Phase d => w x ^ 2)
      (Measure.map F (volume.restrict Q)) := by
    exact ((hwSqInt.mono_measure (Measure.restrict_mono hK'D₁ le_rfl)).smul_measure
      (c := c) ENNReal.ofReal_ne_top).mono_measure hmap
  have hleftInt : Integrable
      (fun z : ℝ × GKEK.Phase d => (w (F z)) ^ 2) (volume.restrict Q) :=
    hwSqIntMap.comp_measurable hF
  have hthermal := thermal_norm x₀ 1 ε 1 (Or.inl rfl) hε hε_le one_pos
    (kineticUpperCylinder (d := d) 1) hQopen hQbounded hQtime K'
    (fun z hz => hprojection x₀ hx₀ 1 (Or.inl rfl) ε hε hsmall z hz)
    (fun x => ENNReal.ofReal (w x ^ 2)) hφ
  have hlintegralSubset :
      (∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂(volume.restrict K')) ≤
      ∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂(volume.restrict D₁) :=
    lintegral_mono_set hK'D₁
  have hleftNonneg : 0 ≤ᵐ[volume.restrict (kineticUpperCylinder (d := d) 1)]
      (fun z : ℝ × GKEK.Phase d =>
        (w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hε_le z).2) ^ 2) :=
    ae_of_all _ (fun z => sq_nonneg _)
  have hrightNonneg : 0 ≤ᵐ[volume.restrict D₁] (fun x : GKEK.Phase d => w x ^ 2) :=
    ae_of_all _ (fun x => sq_nonneg _)
  have hrightEq := ofReal_integral_eq_lintegral_ofReal hwSqInt hrightNonneg
  have hleftEq := ofReal_integral_eq_lintegral_ofReal hleftInt hleftNonneg
  have hcoef_nonneg : 0 ≤ (1 : ℝ) / ε ^ (3 * d : ℕ) := by positivity
  have hboundENN :
      ENNReal.ofReal
          (∫ z in kineticUpperCylinder (d := d) 1,
            (w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hε_le z).2) ^ 2 ∂volume) ≤
        ENNReal.ofReal ((1 : ℝ) / ε ^ (3 * d : ℕ) *
          ∫ x in D₁, w x ^ 2 ∂volume) := by
    have hscaled : ENNReal.ofReal ((1 : ℝ) / ε ^ (3 * d : ℕ)) *
        ∫⁻ x in K', ENNReal.ofReal (w x ^ 2) ∂volume ≤
      ENNReal.ofReal ((1 : ℝ) / ε ^ (3 * d : ℕ)) *
        ∫⁻ x in D₁, ENNReal.ofReal (w x ^ 2) ∂volume := by
      gcongr
    calc
      _ = ∫⁻ z in kineticUpperCylinder (d := d) 1,
          ENNReal.ofReal
            (w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hε_le z).2 ^ 2) ∂volume := hleftEq
      _ ≤ ENNReal.ofReal ((1 : ℝ) / ε ^ (3 * d : ℕ)) *
          ∫⁻ x in K', ENNReal.ofReal (w x ^ 2) ∂volume := hthermal
      _ ≤ ENNReal.ofReal ((1 : ℝ) / ε ^ (3 * d : ℕ)) *
          ∫⁻ x in D₁, ENNReal.ofReal (w x ^ 2) ∂volume := hscaled
      _ = ENNReal.ofReal ((1 : ℝ) / ε ^ (3 * d : ℕ) *
          ∫ x in D₁, w x ^ 2 ∂volume) := by
            rw [← hrightEq, ← ENNReal.ofReal_mul hcoef_nonneg]
  have hpower : (1 : ℝ) / ε ^ (3 * d : ℕ) = ε ^ (-(3 * (d : ℝ))) := by
    have hpow : ε ^ (3 * (d : ℝ)) = ε ^ (3 * d : ℕ) := by
      rw [show 3 * (d : ℝ) = ((3 * d : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast ε (3 * d)
    rw [one_div, ← hpow, ← Real.rpow_neg hε.le]
  have hrightNonnegReal : 0 ≤ ε ^ (-(3 * (d : ℝ))) *
      ∫ x in D₁, w x ^ 2 ∂volume := by
    exact mul_nonneg (Real.rpow_nonneg hε.le _) (integral_nonneg (fun _ => sq_nonneg _))
  apply (ENNReal.ofReal_le_ofReal_iff hrightNonnegReal).mp
  simpa [hpower] using hboundENN

end GKEK.Internal.Wells
