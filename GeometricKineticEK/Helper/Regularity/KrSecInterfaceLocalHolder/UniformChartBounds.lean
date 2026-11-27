/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrThmB
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.RescaledInputs

/-! # Uniform local-holder bounds on kinetic charts -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

private def uniformHolderChartMap {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
  fun z => GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z)

private noncomputable def uniformHolderChartUnmap {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
  fun z => GKEK.kineticDilation h⁻¹ (by positivity)
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)

private theorem uniformHolderMulCancelRight {d : ℕ} (a z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul a (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd]
    apply Prod.ext
    · change WithLp.fst a.2 +
        (-WithLp.fst a.2 + a.1 • WithLp.snd a.2 + WithLp.fst z.2 +
          z.1 • -WithLp.snd a.2) +
          (-a.1 + z.1) • WithLp.snd a.2 = WithLp.fst z.2
      module
    · change WithLp.snd a.2 + (-WithLp.snd a.2 + WithLp.snd z.2) =
        WithLp.snd z.2
      module

private theorem uniformHolderMulCancelLeft {d : ℕ} (a z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) (GKEK.kolmogorovMul a z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd,
      neg_add_cancel_left, smul_neg]
    apply Prod.ext
    · change -WithLp.fst a.2 + a.1 • WithLp.snd a.2 +
        (WithLp.fst a.2 + WithLp.fst z.2 + z.1 • WithLp.snd a.2) -
          (a.1 + z.1) • WithLp.snd a.2 = WithLp.fst z.2
      module
    · rfl

private theorem uniformHolderDilationInverse {d : ℕ} (h : ℝ) (hh : 0 < h)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation h hh (GKEK.kineticDilation h⁻¹ (by positivity) z) = z ∧
      GKEK.kineticDilation h⁻¹ (by positivity) (GKEK.kineticDilation h hh z) = z := by
  have h1 : h * h⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hh)
  have h2 : h ^ 2 * (h⁻¹) ^ 2 = 1 := by field_simp [ne_of_gt hh]
  have h3 : h ^ 3 * (h⁻¹) ^ 3 = 1 := by field_simp [ne_of_gt hh]
  have hi1 : h⁻¹ * h = 1 := inv_mul_cancel₀ (ne_of_gt hh)
  have hi2 : (h⁻¹) ^ 2 * h ^ 2 = 1 := by simpa [mul_comm] using h2
  have hi3 : (h⁻¹) ^ 3 * h ^ 3 = 1 := by simpa [mul_comm] using h3
  constructor
  · ext
    · simp only [GKEK.kineticDilation]
      calc
        h ^ 2 * ((h⁻¹) ^ 2 * z.1) = (h ^ 2 * (h⁻¹) ^ 2) * z.1 := by ring
        _ = z.1 := by rw [h2, one_mul]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd]
      apply Prod.ext
      · change h ^ 3 • ((h⁻¹) ^ 3 • WithLp.fst z.2) = WithLp.fst z.2
        rw [smul_smul, h3, one_smul]
      · change h • (h⁻¹ • WithLp.snd z.2) = WithLp.snd z.2
        rw [smul_smul, h1, one_smul]
  · ext
    · simp only [GKEK.kineticDilation]
      calc
        (h⁻¹) ^ 2 * (h ^ 2 * z.1) = ((h⁻¹) ^ 2 * h ^ 2) * z.1 := by ring
        _ = z.1 := by rw [hi2, one_mul]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd]
      apply Prod.ext
      · change (h⁻¹) ^ 3 • (h ^ 3 • WithLp.fst z.2) = WithLp.fst z.2
        rw [smul_smul, hi3, one_smul]
      · change h⁻¹ • (h • WithLp.snd z.2) = WithLp.snd z.2
        rw [smul_smul, hi1, one_smul]

private theorem uniformHolderMapUnmap {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a z : ℝ × GKEK.Phase d) :
    uniformHolderChartMap h hh a (uniformHolderChartUnmap h hh a z) = z := by
  simp only [uniformHolderChartMap, uniformHolderChartUnmap]
  rw [(uniformHolderDilationInverse h hh
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)).1]
  exact uniformHolderMulCancelRight a z

private theorem uniformHolderUnmapMap {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a z : ℝ × GKEK.Phase d) :
    uniformHolderChartUnmap h hh a (uniformHolderChartMap h hh a z) = z := by
  simp only [uniformHolderChartUnmap, uniformHolderChartMap]
  rw [uniformHolderMulCancelLeft,
    (uniformHolderDilationInverse h hh z).2]

private theorem uniformHolderChartImage {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder h hh a =
      uniformHolderChartMap h hh a ''
        GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) := by
  have himage := (GKEK.Internal.Regularity.cylinders (d := d) h hh a).2.2.1
  change GKEK.kineticCylinder h hh a =
    (fun z => GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z)) '' _
  simpa [GKEK.kolmogorovLeftTranslate, uniformHolderChartMap,
    Set.image_image] using himage

private theorem uniformHolderChartMapRestrict {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) :
    Measure.map (uniformHolderChartMap h hh a)
        (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0))) =
      ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) •
        volume.restrict (GKEK.kineticCylinder h hh a) := by
  let Φ := uniformHolderChartMap h hh a
  let Q₁ := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  let Qh := GKEK.kineticCylinder h hh a
  have hΦmeas : Measurable Φ := by
    fun_prop [uniformHolderChartMap, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hQh : MeasurableSet Qh := by
    simp only [Qh, GKEK.kineticCylinder, Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
          (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))
  have hpre : Φ ⁻¹' Qh = Q₁ := by
    change (fun z => GKEK.kolmogorovMul a
      (GKEK.kineticDilation h hh z)) ⁻¹' GKEK.kineticCylinder h hh a = _
    exact pullbackCylinderPreimage h hh a
  have hsets (E : Set (ℝ × GKEK.Phase d)) :
      Φ ⁻¹' E ∩ Q₁ = Φ ⁻¹' (E ∩ Qh) := by
    rw [← hpre]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage]
  have hglobal : Measure.map Φ volume =
      ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) • volume := by
    change Measure.map (fun z => GKEK.kolmogorovMul a
      (GKEK.kineticDilation h hh z)) volume = _
    exact pullbackMapVolume h hh a
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hΦmeas hE,
    Measure.restrict_apply (hΦmeas hE), hsets E]
  calc
    volume (Φ ⁻¹' (E ∩ Qh)) = (Measure.map Φ volume) (E ∩ Qh) := by
      rw [Measure.map_apply hΦmeas (hE.inter hQh)]
    _ = (ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) • volume) (E ∩ Qh) := by
      rw [hglobal]
    _ = ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) * volume (E ∩ Qh) := by
      rw [smul_apply, smul_eq_mul]
    _ = (ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) • volume.restrict Qh) E := by
      rw [smul_apply, Measure.restrict_apply hE, smul_eq_mul]

private noncomputable def uniformHolderEuclideanDistance {d : ℕ}
    (z z' : ℝ × GKEK.Phase d) : ℝ :=
  Real.sqrt (|z.1 - z'.1| ^ 2 + ‖z.2.q - z'.2.q‖ ^ 2 +
    ‖z.2.p - z'.2.p‖ ^ 2)

private theorem uniformHolderMetricComponents {d : ℕ}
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

private theorem uniformHolderInverseDistanceBound {d : ℕ} (h : ℝ) (hh : 0 < h)
    (hhOne : h ≤ 1) (a z z' : ℝ × GKEK.Phase d) :
    uniformHolderEuclideanDistance
        (uniformHolderChartUnmap h hh a z) (uniformHolderChartUnmap h hh a z') ≤
      2 * (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by
  have hInv : 1 ≤ h⁻¹ := (one_le_inv₀ hh).2 hhOne
  have hscale : 0 < (h⁻¹) ^ 3 := by positivity
  have hpow2 : (h⁻¹) ^ 2 ≤ (h⁻¹) ^ 3 := by nlinarith
  have hpow1 : h⁻¹ ≤ (h⁻¹) ^ 3 := by nlinarith
  have htcoord (x : ℝ × GKEK.Phase d) :
      (uniformHolderChartUnmap h hh a x).1 =
        (h⁻¹) ^ 2 * (x.1 - a.1) := by
    simp only [uniformHolderChartUnmap, GKEK.kineticDilation,
      GKEK.kolmogorovMul, GKEK.kolmogorovInv]
    ring_nf
  have hqcoord (x : ℝ × GKEK.Phase d) :
      (uniformHolderChartUnmap h hh a x).2.q =
        (h⁻¹) ^ 3 • (x.2.q - a.2.q - (x.1 - a.1) • a.2.p) := by
    simp [uniformHolderChartUnmap, GKEK.kineticDilation,
      GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    module
  have hpcoord (x : ℝ × GKEK.Phase d) :
      (uniformHolderChartUnmap h hh a x).2.p = h⁻¹ • (x.2.p - a.2.p) := by
    simp [uniformHolderChartUnmap, GKEK.kineticDilation,
      GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    module
  have hD := uniformHolderMetricComponents z z'
  let L : ℝ := (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z'
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have htL : |(uniformHolderChartUnmap h hh a z).1 -
      (uniformHolderChartUnmap h hh a z').1| ≤ L := by
    rw [htcoord, htcoord]
    have htime : |z.1 - z'.1| ≤ dist z z' := hD.1
    have habs : |(z.1 - a.1) - (z'.1 - a.1)| = |z.1 - z'.1| := by
      congr 1
      ring
    calc
      |(h⁻¹) ^ 2 * (z.1 - a.1) - (h⁻¹) ^ 2 * (z'.1 - a.1)| =
          (h⁻¹) ^ 2 * |z.1 - z'.1| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity), habs]
      _ ≤ (h⁻¹) ^ 3 * dist z z' :=
        mul_le_mul hpow2 htime (abs_nonneg _) hscale.le
      _ ≤ L := by
        have hcoeff : (h⁻¹) ^ 3 ≤ (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) := by
          nlinarith [mul_nonneg hscale.le (norm_nonneg a.2.p)]
        dsimp [L]
        calc
          (h⁻¹) ^ 3 * dist z z' ≤
              ((h⁻¹) ^ 3 * (1 + ‖a.2.p‖)) * dist z z' :=
            mul_le_mul_of_nonneg_right hcoeff dist_nonneg
          _ = (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by ring
  have hqL : ‖(uniformHolderChartUnmap h hh a z).2.q -
      (uniformHolderChartUnmap h hh a z').2.q‖ ≤ L := by
    rw [hqcoord, hqcoord, ← smul_sub]
    have hqdiff :
        (z.2.q - a.2.q - (z.1 - a.1) • a.2.p) -
          (z'.2.q - a.2.q - (z'.1 - a.1) • a.2.p) =
            (z.2.q - z'.2.q) - (z.1 - z'.1) • a.2.p := by module
    rw [hqdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
    have hsum : ‖z.2.q - z'.2.q - (z.1 - z'.1) • a.2.p‖ ≤
        dist z z' * (1 + ‖a.2.p‖) := by
      calc
        _ ≤ ‖z.2.q - z'.2.q‖ + ‖(z.1 - z'.1) • a.2.p‖ := norm_sub_le _ _
        _ = ‖z.2.q - z'.2.q‖ + |z.1 - z'.1| * ‖a.2.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ dist z z' + dist z z' * ‖a.2.p‖ :=
          add_le_add hD.2.1 (mul_le_mul_of_nonneg_right hD.1 (norm_nonneg _))
        _ = _ := by ring
    calc
      (h⁻¹) ^ 3 * ‖z.2.q - z'.2.q - (z.1 - z'.1) • a.2.p‖ ≤
          (h⁻¹) ^ 3 * (dist z z' * (1 + ‖a.2.p‖)) :=
            mul_le_mul_of_nonneg_left hsum hscale.le
      _ = L := by dsimp [L]; ring
  have hpL : ‖(uniformHolderChartUnmap h hh a z).2.p -
      (uniformHolderChartUnmap h hh a z').2.p‖ ≤ L := by
    have hpdiff : (z.2.p - a.2.p) - (z'.2.p - a.2.p) = z.2.p - z'.2.p := by module
    rw [hpcoord, hpcoord, ← smul_sub, hpdiff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    dsimp [L]
    calc
      h⁻¹ * ‖z.2.p - z'.2.p‖ ≤ (h⁻¹) ^ 3 * dist z z' :=
        mul_le_mul hpow1 hD.2.2 (norm_nonneg _) hscale.le
      _ ≤ (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by
        have hcoeff : (h⁻¹) ^ 3 ≤ (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) := by
          nlinarith [mul_nonneg hscale.le (norm_nonneg a.2.p)]
        calc
          (h⁻¹) ^ 3 * dist z z' ≤
              ((h⁻¹) ^ 3 * (1 + ‖a.2.p‖)) * dist z z' :=
            mul_le_mul_of_nonneg_right hcoeff dist_nonneg
          _ = (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by ring
  have htSq : ((uniformHolderChartUnmap h hh a z).1 -
      (uniformHolderChartUnmap h hh a z').1) ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs]
    let t := (uniformHolderChartUnmap h hh a z).1 -
      (uniformHolderChartUnmap h hh a z').1
    have hmul := mul_nonneg (sub_nonneg.mpr htL) (add_nonneg hL (abs_nonneg t))
    nlinarith [hmul]
  have hqSq : ‖(uniformHolderChartUnmap h hh a z).2.q -
      (uniformHolderChartUnmap h hh a z').2.q‖ ^ 2 ≤ L ^ 2 := by
    let q := (uniformHolderChartUnmap h hh a z).2.q -
      (uniformHolderChartUnmap h hh a z').2.q
    have hmul := mul_nonneg (sub_nonneg.mpr hqL) (add_nonneg hL (norm_nonneg q))
    nlinarith [hmul]
  have hpSq : ‖(uniformHolderChartUnmap h hh a z).2.p -
      (uniformHolderChartUnmap h hh a z').2.p‖ ^ 2 ≤ L ^ 2 := by
    let p := (uniformHolderChartUnmap h hh a z).2.p -
      (uniformHolderChartUnmap h hh a z').2.p
    have hmul := mul_nonneg (sub_nonneg.mpr hpL) (add_nonneg hL (norm_nonneg p))
    nlinarith [hmul]
  unfold uniformHolderEuclideanDistance
  have hroot : Real.sqrt
      (|((uniformHolderChartUnmap h hh a z).1 -
          (uniformHolderChartUnmap h hh a z').1)| ^ 2 +
        ‖(uniformHolderChartUnmap h hh a z).2.q -
          (uniformHolderChartUnmap h hh a z').2.q‖ ^ 2 +
        ‖(uniformHolderChartUnmap h hh a z).2.p -
          (uniformHolderChartUnmap h hh a z').2.p‖ ^ 2) ≤ 2 * L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [sq_abs]
    nlinarith [htSq, hqSq, hpSq, sq_nonneg L]
  calc
    _ ≤ 2 * L := hroot
    _ = 2 * (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by dsimp [L]; ring

/-- A step in the proof of the Hölder estimate on strict cylinder pairs, and, : every contained
chart has a representative with common Hölder exponent and bounds, with the source's velocity-center
factor. -/
theorem localHolderUniformChartBounds {d : ℕ} (hd : 0 < d)
    (r₁ r₀ h γ ε M_B : ℝ) (hr₁ : 0 < r₁) (hr₀ : 0 < r₀)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hdiff : 0 < γ * ε) (hMB : 0 ≤ M_B) :
    ∃ α K : ℝ, 0 < α ∧ α < 1 ∧ 0 < K ∧
      ∀ (z₀ : ℝ × GKEK.Phase d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (s f : ℝ × GKEK.Phase d → ℝ),
        let Q₀ := GKEK.kineticCylinder r₀ hr₀ z₀
        let N := (eLpNorm f 2 (volume.restrict Q₀)).toReal +
          (eLpNorm s ⊤ (volume.restrict Q₀)).toReal
        GKEK.IsKineticCylinderLocalWeakSolution r₀ hr₀ z₀ γ ε B s f →
        (∀ᵐ z ∂volume.restrict Q₀, ‖B z‖ ≤ M_B) →
        ∀ a ∈ GKEK.kineticCylinder r₁ hr₁ z₀,
          GKEK.kineticCylinder (2 * h) (by positivity) a ⊆ Q₀ →
          let Qh := GKEK.kineticCylinder h hh a
          ∃ ga : ℝ × GKEK.Phase d → ℝ,
            ContinuousOn ga Qh ∧ ga =ᵐ[volume.restrict Qh] f ∧
            (∀ z ∈ Qh, |ga z| ≤ K * N) ∧
            ∀ z ∈ Qh, ∀ z' ∈ Qh,
              |ga z - ga z'| ≤
                K * (1 + ‖z₀.2.p‖) ^ α * N * dist z z' ^ α := by
  let Λ : ℝ := max (γ * ε) M_B
  obtain ⟨α, Cb, hαpos, hαlt, hCb, hBapply⟩ :=
    GKEK.Internal.Regularity.holderTheorem (d := d) hd (γ * ε) Λ
  let fac : ℝ := h ^ (-(2 * (d : ℝ) + 1))
  let D : ℝ := 2 * (h⁻¹) ^ 3 * (1 + r₁)
  let K : ℝ := Cb * fac * max 1 (D ^ α)
  have hαnonneg : 0 ≤ α := hαpos.le
  have hfacpos : 0 < fac := by
    dsimp [fac]
    exact Real.rpow_pos_of_pos hh _
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  have hDpow : 0 ≤ D ^ α := Real.rpow_nonneg hDpos.le α
  have hKpos : 0 < K := by
    dsimp [K]
    have hmax : 0 < max 1 (D ^ α) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    positivity
  refine ⟨α, K, hαpos, hαlt, hKpos, ?_⟩
  intro z₀ B s f
  dsimp only
  intro hlocal hB a ha hchart
  let Q₀ : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r₀ hr₀ z₀
  let N : ℝ := (eLpNorm f 2 (volume.restrict Q₀)).toReal +
    (eLpNorm s ⊤ (volume.restrict Q₀)).toReal
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 2 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := uniformHolderChartMap h hh a
  let Ψ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := uniformHolderChartUnmap h hh a
  have hN : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨B', S', hcoef, hweak, hH, hnorm⟩ :=
    localHolderRescaledInputs r₀ h γ ε M_B hr₀ hh hh₁ hdiff hMB
      z₀ a B s f hlocal hB hchart
  have hnorm' :
      (eLpNorm (fun z => f (Φ z)) 2 (volume.restrict Q₂)).toReal +
        (eLpNorm S' ⊤ (volume.restrict Q₂)).toReal ≤ fac * N := by
    simpa [Φ, Q₂, Q₀, N, fac, uniformHolderChartMap] using hnorm
  have hF := hBapply
      (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d))
      B' S' (fun z => f (Φ z)) hcoef hweak hH
  rcases hF with ⟨F, hFcont, hFae, hFbound⟩
  have hΦcont : Continuous Φ := by
    change Continuous (fun z => GKEK.kolmogorovMul a
      (GKEK.kineticDilation h hh z))
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hΨcont : Continuous Ψ := by
    change Continuous (fun z => GKEK.kineticDilation h⁻¹ (by positivity)
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z))
    fun_prop [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hImage : GKEK.kineticCylinder h hh a = Φ '' Q₁ := by
    change GKEK.kineticCylinder h hh a =
      (fun z => GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z)) '' _
    exact uniformHolderChartImage h hh a
  have hΨQ : ∀ z ∈ GKEK.kineticCylinder h hh a, Ψ z ∈ Q₁ := by
    intro z hz
    rw [hImage] at hz
    rcases hz with ⟨x, hx, hxz⟩
    have hzx : Ψ z = x := by
      rw [← hxz]
      exact uniformHolderUnmapMap h hh a x
    rw [hzx]
    exact hx
  have hQhMeas : MeasurableSet (GKEK.kineticCylinder h hh a) := by
    simp only [GKEK.kineticCylinder, Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
          (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))
  have hPhiEmb : MeasurableEmbedding Φ := by
    have hsurj : Function.Surjective Φ := fun z => ⟨Ψ z,
      uniformHolderMapUnmap h hh a z⟩
    have hRange : MeasurableSet (Set.range Φ) := by
      rw [Set.range_eq_univ.mpr hsurj]
      exact MeasurableSet.univ
    exact MeasurableEmbedding.of_measurable_inverse hΦcont.measurable hRange
      hΨcont.measurable (fun z => uniformHolderUnmapMap h hh a z)
  let g : ℝ × GKEK.Phase d → ℝ := fun z => F (Ψ z)
  have hgcont : ContinuousOn g (GKEK.kineticCylinder h hh a) := by
    change ContinuousOn (fun z => F (Ψ z)) (GKEK.kineticCylinder h hh a)
    exact hFcont.comp hΨcont.continuousOn hΨQ
  have hFaeComp : ∀ᵐ z ∂volume.restrict Q₁,
      (fun x => F (Ψ x) = f x) (Φ z) := by
    filter_upwards [hFae] with z hz
    calc
      F (Ψ (Φ z)) = F z := by
        change F (uniformHolderChartUnmap h hh a
          (uniformHolderChartMap h hh a z)) = F z
        rw [uniformHolderUnmapMap]
      _ = f (Φ z) := hz
  have hFaeMap : ∀ᵐ z ∂(volume.restrict Q₁).map Φ,
      F (Ψ z) = f z := hPhiEmb.ae_map_iff.2 hFaeComp
  have hMap : Measure.map Φ (volume.restrict Q₁) =
      ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) •
        volume.restrict (GKEK.kineticCylinder h hh a) := by
    simpa [Φ, Q₁, uniformHolderChartMap] using
      uniformHolderChartMapRestrict h hh a
  have hscale : ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hFaePhysical : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder h hh a),
      g z = f z := by
    simpa only [hMap, Measure.ae_ennreal_smul_measure_eq hscale, g, Ψ] using hFaeMap
  have hKcoef : Cb * fac * D ^ α ≤ K := by
    dsimp [K]
    exact mul_le_mul_of_nonneg_left (le_max_right 1 (D ^ α))
      (mul_nonneg hCb.le hfacpos.le)
  have hCbFac : Cb * fac ≤ K := by
    dsimp [K]
    calc
      Cb * fac = Cb * fac * 1 := by ring
      _ ≤ Cb * fac * max 1 (D ^ α) :=
        mul_le_mul_of_nonneg_left (le_max_left 1 (D ^ α))
          (mul_nonneg hCb.le hfacpos.le)
  have hP : 0 < 1 + ‖z₀.2.p‖ := by positivity
  have hChartSup : ∀ z ∈ GKEK.kineticCylinder h hh a, |g z| ≤ K * N := by
    intro z hz
    have hbound := (hFbound (Ψ z) (hΨQ z hz)).1
    calc
      |g z| ≤ Cb * ((eLpNorm (fun z => f (Φ z)) 2
          (volume.restrict Q₂)).toReal +
        (eLpNorm S' ⊤ (volume.restrict Q₂)).toReal) := by simpa [g, Ψ] using hbound
      _ ≤ Cb * (fac * N) := mul_le_mul_of_nonneg_left hnorm' hCb.le
      _ = (Cb * fac) * N := by ring
      _ ≤ K * N := mul_le_mul_of_nonneg_right hCbFac hN
  have hChartHolder : ∀ z ∈ GKEK.kineticCylinder h hh a,
      ∀ z' ∈ GKEK.kineticCylinder h hh a,
        |g z - g z'| ≤ K * (1 + ‖z₀.2.p‖) ^ α * N * dist z z' ^ α := by
    intro z hz z' hz'
    by_cases hzz' : z ≠ z'
    · have hneq : Ψ z ≠ Ψ z' := by
        intro heq
        apply hzz'
        calc
          z = Φ (Ψ z) := (uniformHolderMapUnmap h hh a z).symm
          _ = Φ (Ψ z') := congrArg Φ heq
          _ = z' := uniformHolderMapUnmap h hh a z'
      have hFholder := (hFbound (Ψ z) (hΨQ z hz)).2
      have hFbound' := hFholder (Ψ z) (Ψ z')
        (hΨQ z hz) (hΨQ z' hz') hneq
      have hEuclidean :
          uniformHolderEuclideanDistance (Ψ z) (Ψ z') ≤
            D * (1 + ‖z₀.2.p‖) * dist z z' := by
        have haMom : ‖a.2.p - z₀.2.p‖ < r₁ := ha.2.2.2
        have haNorm : ‖a.2.p‖ ≤ ‖a.2.p - z₀.2.p‖ + ‖z₀.2.p‖ := by
          calc
            ‖a.2.p‖ = ‖(a.2.p - z₀.2.p) + z₀.2.p‖ := by congr 1; abel
            _ ≤ ‖a.2.p - z₀.2.p‖ + ‖z₀.2.p‖ := norm_add_le _ _
        have haFactor : 1 + ‖a.2.p‖ ≤ (1 + r₁) * (1 + ‖z₀.2.p‖) := by
          have hmul := mul_nonneg hr₁.le (norm_nonneg z₀.2.p)
          nlinarith
        calc
          _ ≤ 2 * (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' :=
            uniformHolderInverseDistanceBound h hh hh₁ a z z'
          _ ≤ 2 * (h⁻¹) ^ 3 * ((1 + r₁) *
              (1 + ‖z₀.2.p‖)) * dist z z' := by
                gcongr
          _ = D * (1 + ‖z₀.2.p‖) * dist z z' := by
                dsimp [D]
                ring
      have hEuclideanPow :
          uniformHolderEuclideanDistance (Ψ z) (Ψ z') ^ α ≤
            D ^ α * (1 + ‖z₀.2.p‖) ^ α * dist z z' ^ α := by
        have hdist0 : 0 ≤ dist z z' := dist_nonneg
        have hEuclidean0 : 0 ≤ uniformHolderEuclideanDistance (Ψ z) (Ψ z') := by
          unfold uniformHolderEuclideanDistance
          positivity
        calc
          _ ≤ (D * (1 + ‖z₀.2.p‖) * dist z z') ^ α :=
            Real.rpow_le_rpow hEuclidean0 hEuclidean hαnonneg
          _ = D ^ α * (1 + ‖z₀.2.p‖) ^ α * dist z z' ^ α := by
            rw [Real.mul_rpow (mul_nonneg hDpos.le hP.le) hdist0,
              Real.mul_rpow hDpos.le hP.le]
      have hEuclideanPowNonneg :
          0 ≤ uniformHolderEuclideanDistance (Ψ z) (Ψ z') ^ α := by
        unfold uniformHolderEuclideanDistance
        positivity
      have hNormFactor :
          (eLpNorm (fun z => f (Φ z)) 2 (volume.restrict Q₂)).toReal +
              (eLpNorm S' ⊤ (volume.restrict Q₂)).toReal ≤ fac * N := hnorm'
      have hrestNonneg :
          0 ≤ (1 + ‖z₀.2.p‖) ^ α * N * dist z z' ^ α := by positivity
      have hcoefBound : Cb * fac * D ^ α ≤ K := hKcoef
      calc
        |g z - g z'| ≤ Cb *
            uniformHolderEuclideanDistance (Ψ z) (Ψ z') ^ α *
              ((eLpNorm (fun z => f (Φ z)) 2
                  (volume.restrict Q₂)).toReal +
                (eLpNorm S' ⊤ (volume.restrict Q₂)).toReal) := by
            simpa [g, Ψ, uniformHolderEuclideanDistance] using hFbound'
        _ ≤ Cb * (D ^ α * (1 + ‖z₀.2.p‖) ^ α * dist z z' ^ α) *
              (fac * N) := by
            calc
              _ ≤ Cb * uniformHolderEuclideanDistance (Ψ z) (Ψ z') ^ α *
                  (fac * N) :=
                    mul_le_mul_of_nonneg_left hNormFactor
                      (mul_nonneg hCb.le hEuclideanPowNonneg)
              _ ≤ Cb * (D ^ α * (1 + ‖z₀.2.p‖) ^ α * dist z z' ^ α) *
                    (fac * N) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hEuclideanPow (hCb.le))
                      (mul_nonneg hfacpos.le hN)
        _ = (Cb * fac * D ^ α) *
              ((1 + ‖z₀.2.p‖) ^ α * N * dist z z' ^ α) := by ring
        _ ≤ K * (1 + ‖z₀.2.p‖) ^ α * N * dist z z' ^ α := by
            calc
              _ ≤ K * ((1 + ‖z₀.2.p‖) ^ α * N * dist z z' ^ α) :=
                mul_le_mul_of_nonneg_right hcoefBound hrestNonneg
              _ = _ := by ring
    · have heq : z = z' := not_ne_iff.mp hzz'
      subst z'
      simp [Real.zero_rpow (ne_of_gt hαpos)]
  exact ⟨g, hgcont, hFaePhysical, hChartSup, hChartHolder⟩

end GKEK.Internal.Regularity

end
