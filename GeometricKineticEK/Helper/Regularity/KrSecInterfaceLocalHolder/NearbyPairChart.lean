/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders

/-! # A shared chart for nearby points -/

@[expose] public section

namespace GKEK.Internal.Regularity

private theorem localHolderNearbyPairMetricComponents {d : ℕ}
    (z z' : ℝ × GKEK.Phase d) :
    |z.1 - z'.1| ≤ dist z z' ∧
      ‖z.2.q - z'.2.q‖ ≤ dist z z' ∧
      ‖z.2.p - z'.2.p‖ ≤ dist z z' := by
  have ht := norm_fst_le (z - z')
  have hp := norm_snd_le (z - z')
  refine ⟨?_, ?_, ?_⟩
  · simpa [dist_eq_norm, Real.norm_eq_abs] using ht
  · calc
      ‖z.2.q - z'.2.q‖ = ‖(z - z').2.q‖ := by congr 1
      _ ≤ ‖(z - z').2‖ := by
        simpa [GKEK.Phase.q] using
          WithLp.norm_fst_le (GKEK.Pos d) ((z - z').2)
      _ ≤ ‖z - z'‖ := hp
      _ = dist z z' := by rw [dist_eq_norm]
  · calc
      ‖z.2.p - z'.2.p‖ = ‖(z - z').2.p‖ := by congr 1
      _ ≤ ‖(z - z').2‖ := by
        simpa [GKEK.Phase.p] using
          WithLp.norm_snd_le (GKEK.Pos d) ((z - z').2)
      _ ≤ ‖z - z'‖ := hp
      _ = dist z z' := by rw [dist_eq_norm]

/-- A step in the proof of the Hölder estimate on strict cylinder pairs, and the kinetic-cylinder
convention: sufficiently close points in one cylinder lie together in a smaller cylinder centered at
the later point. -/
theorem localHolderNearbyPairChart (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    ∃ L : ℝ, 0 < L ∧ ∀ {d : ℕ} (z₀ : ℝ × GKEK.Phase d),
      let Q := GKEK.kineticCylinder r hr z₀
      ∀ z ∈ Q, ∀ z' ∈ Q,
        L * (1 + ‖z₀.2.p‖) * dist z z' < 1 →
          ∃ a ∈ Q, z ∈ GKEK.kineticCylinder h hh a ∧
            z' ∈ GKEK.kineticCylinder h hh a := by
  let δ : ℝ := min (h ^ 2) (min h (h ^ 3 / (1 + r)))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδtime : δ ≤ h ^ 2 := min_le_left _ _
  have hδmomentum : δ ≤ h :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hrplus : 0 < 1 + r := by linarith
  have hδposition : δ ≤ h ^ 3 / (1 + r) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hδposition' : (1 + r) * δ ≤ h ^ 3 := by
    have h := (le_div_iff₀ hrplus).mp hδposition
    nlinarith [h]
  refine ⟨δ⁻¹, inv_pos.mpr hδpos, ?_⟩
  intro d z₀
  dsimp only
  intro z hz z' hz' hclose
  change (δ⁻¹ * (1 + ‖z₀.2.p‖)) * dist z z' < 1 at hclose
  have hsmall : (1 + ‖z₀.2.p‖) * dist z z' < δ := by
    have hmul := mul_lt_mul_of_pos_left hclose hδpos
    calc
      (1 + ‖z₀.2.p‖) * dist z z' =
          δ * ((δ⁻¹ * (1 + ‖z₀.2.p‖)) * dist z z') := by
            field_simp [ne_of_gt hδpos]
      _ < δ := by simpa only [mul_one] using hmul
  have hpair (x y : ℝ × GKEK.Phase d)
      (hx : x ∈ GKEK.kineticCylinder r hr z₀)
      (hy : y ∈ GKEK.kineticCylinder r hr z₀)
      (hxy : x.1 ≤ y.1)
      (hxySmall : (1 + ‖z₀.2.p‖) * dist x y < δ) :
      ∃ a ∈ GKEK.kineticCylinder r hr z₀,
        x ∈ GKEK.kineticCylinder h hh a ∧
          y ∈ GKEK.kineticCylinder h hh a := by
    have hfac : 1 ≤ 1 + ‖z₀.2.p‖ := by
      linarith [norm_nonneg z₀.2.p]
    have hdist : dist x y < δ := by
      have hle : dist x y ≤ (1 + ‖z₀.2.p‖) * dist x y := by
        calc
          dist x y = 1 * dist x y := by ring
          _ ≤ (1 + ‖z₀.2.p‖) * dist x y :=
            mul_le_mul_of_nonneg_right hfac (dist_nonneg)
      exact lt_of_le_of_lt hle hxySmall
    have hsmallPosition : dist x y * (1 + ‖y.2.p‖) < h ^ 3 := by
      have hpyDiff : ‖y.2.p - z₀.2.p‖ < r := hy.2.2.2
      have hpyTriangle : ‖y.2.p‖ ≤
          ‖y.2.p - z₀.2.p‖ + ‖z₀.2.p‖ := by
        calc
          ‖y.2.p‖ = ‖(y.2.p - z₀.2.p) + z₀.2.p‖ := by
            (congr 1; abel)
          _ ≤ ‖y.2.p - z₀.2.p‖ + ‖z₀.2.p‖ := norm_add_le _ _
      have hyCenterMomentum :
          1 + ‖y.2.p‖ ≤ (1 + r) * (1 + ‖z₀.2.p‖) := by
        nlinarith [mul_nonneg hr.le (norm_nonneg z₀.2.p)]
      calc
        dist x y * (1 + ‖y.2.p‖) =
            (1 + ‖y.2.p‖) * dist x y := by ring
        _ ≤ ((1 + r) * (1 + ‖z₀.2.p‖)) * dist x y :=
          mul_le_mul_of_nonneg_right hyCenterMomentum (dist_nonneg)
        _ = (1 + r) * ((1 + ‖z₀.2.p‖) * dist x y) := by ring
        _ < (1 + r) * δ :=
          mul_lt_mul_of_pos_left hxySmall hrplus
        _ ≤ h ^ 3 := hδposition'
    have hcoords := localHolderNearbyPairMetricComponents x y
    have htimeLag : y.1 - x.1 < h ^ 2 := by
      have habs : |x.1 - y.1| = y.1 - x.1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
        ring
      calc
        y.1 - x.1 = |x.1 - y.1| := habs.symm
        _ ≤ dist x y := hcoords.1
        _ < h ^ 2 := lt_of_lt_of_le hdist hδtime
    have hposition :
        ‖x.2.q - y.2.q - (x.1 - y.1) • y.2.p‖ < h ^ 3 := by
      calc
        ‖x.2.q - y.2.q - (x.1 - y.1) • y.2.p‖ ≤
            ‖x.2.q - y.2.q‖ + |x.1 - y.1| * ‖y.2.p‖ := by
          calc
            _ ≤ ‖x.2.q - y.2.q‖ + ‖(x.1 - y.1) • y.2.p‖ := norm_sub_le _ _
            _ = ‖x.2.q - y.2.q‖ + |x.1 - y.1| * ‖y.2.p‖ := by
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ dist x y + dist x y * ‖y.2.p‖ := by
          exact add_le_add hcoords.2.1
            (mul_le_mul_of_nonneg_right hcoords.1 (norm_nonneg _))
        _ = dist x y * (1 + ‖y.2.p‖) := by ring
        _ < h ^ 3 := hsmallPosition
    have hmomentum : ‖x.2.p - y.2.p‖ < h :=
      lt_of_le_of_lt hcoords.2.2 (lt_of_lt_of_le hdist hδmomentum)
    have hxChart : x ∈ GKEK.kineticCylinder h hh y := by
      change y.1 - h ^ 2 < x.1 ∧ x.1 ≤ y.1 ∧
        ‖x.2.q - y.2.q - (x.1 - y.1) • y.2.p‖ < h ^ 3 ∧
          ‖x.2.p - y.2.p‖ < h
      exact ⟨by linarith, hxy, hposition, hmomentum⟩
    have hyChart : y ∈ GKEK.kineticCylinder h hh y := by
      change y.1 - h ^ 2 < y.1 ∧ y.1 ≤ y.1 ∧
        ‖y.2.q - y.2.q - (y.1 - y.1) • y.2.p‖ < h ^ 3 ∧
          ‖y.2.p - y.2.p‖ < h
      exact ⟨by nlinarith [sq_pos_of_pos hh], le_rfl,
        by simpa using pow_pos hh 3, by simpa using hh⟩
    exact ⟨y, hy, hxChart, hyChart⟩
  by_cases htime : z.1 ≤ z'.1
  · exact hpair z z' hz hz' htime hsmall
  · have htime' : z'.1 ≤ z.1 := le_of_lt (not_le.mp htime)
    have hsmall' : (1 + ‖z₀.2.p‖) * dist z' z < δ := by
      simpa only [dist_comm] using hsmall
    obtain ⟨a, ha, hz'Chart, hzChart⟩ := hpair z' z hz' hz htime' hsmall'
    exact ⟨a, ha, hzChart, hz'Chart⟩

end GKEK.Internal.Regularity

end
