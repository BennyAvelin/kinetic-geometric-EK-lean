/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.LemKineticUpperThermalSubsolution
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalUpper

/-! # Local upper bound on the unit kinetic cylinder pair -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem kineticUpperUnitTopFace_null {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = (1 / 8 : ℝ)} = 0 := by
  rw [show {z : ℝ × GKEK.Phase d | z.1 = (1 / 8 : ℝ)} =
      ({(1 / 8 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) by
        ext z
        simp]
  rw [MeasureTheory.Measure.volume_eq_prod ℝ (GKEK.Phase d),
    MeasureTheory.Measure.prod_prod]
  simp

private theorem kineticUpperUnitOpenCylinder_ae_closed {d : ℕ} (r : ℝ) (hr : 0 < r) :
    kineticUpperCylinder (d := d) r =ᵐ[volume]
      GKEK.kineticCylinder (d := d) r hr (1 / 8, (0 : GKEK.Phase d)) := by
  have hnotTop : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume,
      z.1 ≠ (1 / 8 : ℝ) := by
    rw [ae_iff]
    simpa using kineticUpperUnitTopFace_null (d := d)
  filter_upwards [hnotTop] with (z : ℝ × GKEK.Phase d) hz
  simp only [kineticUpperCylinder, GKEK.kineticCylinder,
    GKEK.Phase.q, GKEK.Phase.p, one_div]
  constructor
  · rintro ⟨htlo, hthi, hq, hp⟩
    refine ⟨htlo, hthi.le, ?_, ?_⟩
    · simpa only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero,
        sub_zero, smul_zero] using hq
    · simpa only [WithLp.ofLp_zero, Prod.snd_zero, sub_zero] using hp
  · rintro ⟨htlo, hthi, hq, hp⟩
    refine ⟨htlo, lt_of_le_of_ne hthi (by simpa using hz), ?_, ?_⟩
    · simpa only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero,
        sub_zero, smul_zero] using hq
    · simpa only [WithLp.ofLp_zero, Prod.snd_zero, sub_zero] using hp

/-- Equation (eq:kinetic-upper-unit): the fixed unit-cylinder pair satisfies the local subsolution
upper estimate with a constant depending only on dimension, diffusion, and the drift bound. -/
theorem kinetic_upper_unit {d : ℕ} (hd : 1 ≤ d) (γ Bstar : ℝ)
    (hγ : 0 < γ) (hB : 0 ≤ Bstar) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : ℝ × GKEK.Phase d → GKEK.Pos d) (Z : ℝ × GKEK.Phase d → ℝ),
        (∀ᵐ z ∂(volume.restrict
          (GKEK.Internal.Wells.kineticUpperCylinder (d := d) 1)), ‖B z‖ ≤ Bstar) →
        GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d)) γ 1 B Z →
        essSup (fun z => Z z)
            (volume.restrict
              (GKEK.Internal.Wells.kineticUpperCylinder (d := d) (1 / 2))) ≤
          C * (eLpNorm Z 2 (volume.restrict
            (GKEK.Internal.Wells.kineticUpperCylinder (d := d) 1))).toReal := by
  have hsmallAE := kineticUpperUnitOpenCylinder_ae_closed (d := d) (1 / 2)
    (by norm_num)
  have hlargeAE := kineticUpperUnitOpenCylinder_ae_closed (d := d) 1 (by norm_num)
  have hsmallMeasure : volume.restrict (kineticUpperCylinder (d := d) (1 / 2)) =
      volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (1 / 8, (0 : GKEK.Phase d))) :=
    MeasureTheory.Measure.restrict_congr_set hsmallAE
  have hlargeMeasure : volume.restrict (kineticUpperCylinder (d := d) 1) =
      volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d))) :=
    MeasureTheory.Measure.restrict_congr_set hlargeAE
  obtain ⟨C, hC, hlocal⟩ :=
    GKEK.Internal.Cauchy.kineticLocalUpper hd (1 / 2) 1 γ 1 Bstar
      (by norm_num) (by norm_num) (by norm_num) (by simpa using hγ) hB
      ((1 / 8 : ℝ), (0 : GKEK.Phase d))
  refine ⟨C, le_of_lt hC, ?_⟩
  intro B Z hBbound hZsub
  have hBboundClosed : ∀ᵐ z ∂(volume.restrict
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d)))), ‖B z‖ ≤ Bstar := by
    rw [← hlargeMeasure]
    exact hBbound
  have hpointClosed : ∀ᵐ z ∂(volume.restrict
      (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (1 / 8, (0 : GKEK.Phase d)))),
      Z z ≤ C * GKEK.Internal.Cauchy.localLpNorm Z 2
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d))) := by
    simpa using hlocal 0 B Z (by simpa using hBboundClosed) (by simpa using hZsub)
  have hpointOpen : ∀ᵐ z ∂(volume.restrict
      (kineticUpperCylinder (d := d) (1 / 2))),
      Z z ≤ C * (eLpNorm Z 2
        (volume.restrict (kineticUpperCylinder (d := d) 1))).toReal := by
    rw [← hsmallMeasure] at hpointClosed
    filter_upwards [hpointClosed] with z hz
    simpa only [GKEK.Internal.Cauchy.localLpNorm, ← hlargeMeasure] using hz
  have hnonnegLarge : ∀ᵐ z ∂(volume.restrict
      (kineticUpperCylinder (d := d) 1)), 0 ≤ Z z := by
    rw [hlargeMeasure]
    exact hZsub.1
  have hsmallSubset : kineticUpperCylinder (d := d) (1 / 2) ⊆
      kineticUpperCylinder (d := d) 1 :=
    kinetic_upper_cylinder_properties.2
  have hnonnegSmall : ∀ᵐ z ∂(volume.restrict
      (kineticUpperCylinder (d := d) (1 / 2))), 0 ≤ Z z :=
    ae_mono (MeasureTheory.Measure.restrict_mono hsmallSubset le_rfl) hnonnegLarge
  have hsmallVol : 0 < volume (kineticUpperCylinder (d := d) (1 / 2)) :=
    MeasureTheory.Measure.measure_pos_of_nonempty_interior
      volume ⟨0, kinetic_upper_cylinder_properties.1⟩
  have hsmallMeasureNe : volume.restrict
      (kineticUpperCylinder (d := d) (1 / 2)) ≠ 0 := by
    intro hzero
    exact (ne_of_gt hsmallVol) (MeasureTheory.Measure.restrict_eq_zero.mp hzero)
  set_option linter.style.haveILetI false in
  haveI instKineticUpperUnitAeNeBot : NeBot (ae (volume.restrict
      (kineticUpperCylinder (d := d) (1 / 2)))) :=
    MeasureTheory.ae_neBot.mpr hsmallMeasureNe
  have hfbdd : IsCoboundedUnder (· ≤ ·)
      (ae (volume.restrict (kineticUpperCylinder (d := d) (1 / 2))))
      (fun z => Z z) :=
    IsCoboundedUnder.of_frequently_ge (hnonnegSmall.frequently)
  exact essSup_le_of_ae_le _ hpointOpen hfbdd

end GKEK.Internal.Wells

end
