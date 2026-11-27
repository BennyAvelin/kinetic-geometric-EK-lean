/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalUpper
public import GeometricKineticEK.Helper.Wells.Defs

/-! # Manuscript upper route for normalized Poisson bounds -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem poissonNormalizedSup_topFace_null {d : ℕ} :
    volume ({z : ℝ × GKEK.Phase d | z.1 = (1 / 8 : ℝ)}) = 0 := by
  have hset : {z : ℝ × GKEK.Phase d | z.1 = (1 / 8 : ℝ)} =
      ({(1 / 8 : ℝ)} : Set ℝ) ×ˢ Set.univ := by
    ext z
    simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod]
  simp

private theorem poissonNormalizedSup_cylinder_ae_eq {d : ℕ}
    (r : ℝ) (hr : 0 < r) :
    GKEK.kineticCylinder r hr (1 / 8, (0 : GKEK.Phase d)) =ᵐ[volume]
      kineticUpperCylinder (d := d) r := by
  have htop : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume, z.1 ≠ (1 / 8 : ℝ) := by
    rw [ae_iff]
    simpa using poissonNormalizedSup_topFace_null (d := d)
  filter_upwards [htop] with z hztop
  rw [kineticUpperCylinder_eq_kineticOpenCylinder r hr]
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
    GKEK.Phase.q, GKEK.Phase.p, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hleft, htime, hq, hp⟩
    exact ⟨hleft, lt_of_le_of_ne htime hztop, hq, hp⟩
  · rintro ⟨hleft, htime, hq, hp⟩
    exact ⟨hleft, htime.le, hq, hp⟩

/-- The manuscript upper route step in the proof of equation (eq:poisson-normalized-sup): the fixed
translated cylinder pair and drift bound give one local upper-bound constant for both centered
subsolutions. -/
theorem poisson_normalized_sup_manuscript_upper_route {d : ℕ} (hd : 1 ≤ d)
    (γ Bstar : ℝ) (hγ : 0 < γ) (hB : 0 ≤ Bstar)
    (Qminus Qplus : Set (ℝ × GKEK.Phase d))
    (hpair : Qminus = kineticUpperCylinder (d := d) (1 / 2) ∧
      Qplus = kineticUpperCylinder (d := d) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z₁ Z₂ : ℝ × GKEK.Phase d → ℝ)
      (B : ℝ × GKEK.Phase d → GKEK.Pos d),
      (∀ᵐ z ∂(volume.restrict Qplus), ‖B z‖ ≤ Bstar) →
      GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d)) γ 1 B Z₁ →
      GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d)) γ 1 B Z₂ →
      essSup Z₁ (volume.restrict Qminus) ≤
          C * (eLpNorm Z₁ 2 (volume.restrict Qplus)).toReal ∧
        essSup Z₂ (volume.restrict Qminus) ≤
          C * (eLpNorm Z₂ 2 (volume.restrict Qplus)).toReal := by
  obtain ⟨C, hC, hupper⟩ :=
    GKEK.Internal.Cauchy.kineticLocalUpper hd (1 / 2) 1 γ 1 Bstar
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith [hγ]) hB
      (1 / 8, (0 : GKEK.Phase d))
  refine ⟨C, le_of_lt hC, ?_⟩
  intro Z₁ Z₂ B hBpair hsub₁ hsub₂
  have hBupper : ∀ᵐ z ∂volume.restrict (kineticUpperCylinder (d := d) 1),
      ‖B z‖ ≤ Bstar := by
    simpa [hpair.2] using hBpair
  have hBclosed : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder 1 (by norm_num) (1 / 8, (0 : GKEK.Phase d))),
      ‖B z‖ ≤ Bstar := by
    exact (ae_restrict_congr_set
      (poissonNormalizedSup_cylinder_ae_eq (d := d) 1 (by norm_num))).2 hBupper
  have hupper₁ : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (1 / 2) (by norm_num) (1 / 8, (0 : GKEK.Phase d))),
      Z₁ z ≤ C * GKEK.Internal.Cauchy.localLpNorm Z₁ 2
        (GKEK.kineticCylinder 1 (by norm_num) (1 / 8, (0 : GKEK.Phase d))) := by
    simpa using hupper 0 B Z₁ (by simpa using hBclosed) (by simpa using hsub₁)
  have hupper₂ : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (1 / 2) (by norm_num) (1 / 8, (0 : GKEK.Phase d))),
      Z₂ z ≤ C * GKEK.Internal.Cauchy.localLpNorm Z₂ 2
        (GKEK.kineticCylinder 1 (by norm_num) (1 / 8, (0 : GKEK.Phase d))) := by
    simpa using hupper 0 B Z₂ (by simpa using hBclosed) (by simpa using hsub₂)
  have hinner₁ : ∀ᵐ z ∂volume.restrict (kineticUpperCylinder (d := d) (1 / 2)),
      Z₁ z ≤ C * (eLpNorm Z₁ 2
        (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d))))).toReal := by
    have h := (ae_restrict_congr_set
      (poissonNormalizedSup_cylinder_ae_eq (d := d) (1 / 2) (by norm_num))).1 hupper₁
    simpa [GKEK.Internal.Cauchy.localLpNorm] using h
  have hinner₂ : ∀ᵐ z ∂volume.restrict (kineticUpperCylinder (d := d) (1 / 2)),
      Z₂ z ≤ C * (eLpNorm Z₂ 2
        (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d))))).toReal := by
    have h := (ae_restrict_congr_set
      (poissonNormalizedSup_cylinder_ae_eq (d := d) (1 / 2) (by norm_num))).1 hupper₂
    simpa [GKEK.Internal.Cauchy.localLpNorm] using h
  have hnorm₁ : (eLpNorm Z₁ 2
      (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d))))).toReal =
      (eLpNorm Z₁ 2 (volume.restrict Qplus)).toReal := by
    rw [Measure.restrict_congr_set
      (poissonNormalizedSup_cylinder_ae_eq (d := d) 1 (by norm_num)), ← hpair.2]
  have hnorm₂ : (eLpNorm Z₂ 2
      (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d))))).toReal =
      (eLpNorm Z₂ 2 (volume.restrict Qplus)).toReal := by
    rw [Measure.restrict_congr_set
      (poissonNormalizedSup_cylinder_ae_eq (d := d) 1 (by norm_num)), ← hpair.2]
  have hinner₁' : ∀ᵐ z ∂volume.restrict Qminus,
      Z₁ z ≤ C * (eLpNorm Z₁ 2 (volume.restrict Qplus)).toReal := by
    have h := (ae_restrict_congr_set
      (show kineticUpperCylinder (d := d) (1 / 2) =ᵐ[volume]
        Qminus from by rw [hpair.1])).1 hinner₁
    rw [hnorm₁] at h
    exact h
  have hinner₂' : ∀ᵐ z ∂volume.restrict Qminus,
      Z₂ z ≤ C * (eLpNorm Z₂ 2 (volume.restrict Qplus)).toReal := by
    have h := (ae_restrict_congr_set
      (show kineticUpperCylinder (d := d) (1 / 2) =ᵐ[volume]
        Qminus from by rw [hpair.1])).1 hinner₂
    rw [hnorm₂] at h
    exact h
  have hinnerSet : kineticUpperCylinder (d := d) (1 / 2) =ᵐ[volume] Qminus := by
    rw [hpair.1]
  have hnonnegOuter₁ : ∀ᵐ z ∂volume.restrict (kineticUpperCylinder (d := d) 1),
      0 ≤ Z₁ z :=
    (ae_restrict_congr_set
      (poissonNormalizedSup_cylinder_ae_eq (d := d) 1 (by norm_num))).1 hsub₁.1
  have hnonnegOuter₂ : ∀ᵐ z ∂volume.restrict (kineticUpperCylinder (d := d) 1),
      0 ≤ Z₂ z :=
    (ae_restrict_congr_set
      (poissonNormalizedSup_cylinder_ae_eq (d := d) 1 (by norm_num))).1 hsub₂.1
  have hnonnegSmall₁ : ∀ᵐ z ∂volume.restrict (kineticUpperCylinder (d := d) (1 / 2)),
      0 ≤ Z₁ z :=
    ae_restrict_of_ae_restrict_of_subset kinetic_upper_cylinder_properties.2 hnonnegOuter₁
  have hnonnegSmall₂ : ∀ᵐ z ∂volume.restrict (kineticUpperCylinder (d := d) (1 / 2)),
      0 ≤ Z₂ z :=
    ae_restrict_of_ae_restrict_of_subset kinetic_upper_cylinder_properties.2 hnonnegOuter₂
  have hnonneg₁ : ∀ᵐ z ∂volume.restrict Qminus, 0 ≤ Z₁ z :=
    (ae_restrict_congr_set hinnerSet).1 hnonnegSmall₁
  have hnonneg₂ : ∀ᵐ z ∂volume.restrict Qminus, 0 ≤ Z₂ z :=
    (ae_restrict_congr_set hinnerSet).1 hnonnegSmall₂
  have hminusVol : 0 < volume Qminus := by
    rw [hpair.1]
    exact Measure.measure_pos_of_nonempty_interior volume
      ⟨0, kinetic_upper_cylinder_properties.1⟩
  have hminusMeasureNe : volume.restrict Qminus ≠ 0 := by
    intro hzero
    exact (ne_of_gt hminusVol) (Measure.restrict_eq_zero.mp hzero)
  set_option linter.style.haveILetI false in
  haveI instWellsPoissonNormalizedSupAeNeBot : Filter.NeBot
      (ae (volume.restrict Qminus)) := MeasureTheory.ae_neBot.mpr hminusMeasureNe
  have hfbdd₁ : Filter.IsCoboundedUnder (· ≤ ·) (ae (volume.restrict Qminus)) Z₁ := by
    refine ⟨0, ?_⟩
    intro a ha
    have hae : ∀ᵐ z ∂volume.restrict Qminus, Z₁ z ≤ a := Filter.eventually_map.mp ha
    rcases (hnonneg₁.and hae).exists with ⟨z, hznonneg, hza⟩
    exact hznonneg.trans hza
  have hfbdd₂ : Filter.IsCoboundedUnder (· ≤ ·) (ae (volume.restrict Qminus)) Z₂ := by
    refine ⟨0, ?_⟩
    intro a ha
    have hae : ∀ᵐ z ∂volume.restrict Qminus, Z₂ z ≤ a := Filter.eventually_map.mp ha
    rcases (hnonneg₂.and hae).exists with ⟨z, hznonneg, hza⟩
    exact hznonneg.trans hza
  exact ⟨essSup_le_of_ae_le _ hinner₁' hfbdd₁,
    essSup_le_of_ae_le _ hinner₂' hfbdd₂⟩

end GKEK.Internal.Wells

end
