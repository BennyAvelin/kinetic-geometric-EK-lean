/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingGroupLaw

/-!
# Backward kinetic cylinders
-/

@[expose] public section

open MeasureTheory
open Set

namespace GKEK.Internal.Regularity

private theorem dilation_mul {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₁ z₂ : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation r hr (GKEK.kolmogorovMul z₁ z₂) =
      GKEK.kolmogorovMul (GKEK.kineticDilation r hr z₁)
        (GKEK.kineticDilation r hr z₂) := by
  ext <;> simp [GKEK.kineticDilation, GKEK.kolmogorovMul,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, smul_smul] <;> ring_nf

private theorem dilation_inv {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation r hr (GKEK.kineticDilation r⁻¹ (by positivity) z) = z ∧
      GKEK.kineticDilation r⁻¹ (by positivity) (GKEK.kineticDilation r hr z) = z := by
  have hc1 : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
  have hci1 : r⁻¹ * r = 1 := inv_mul_cancel₀ (ne_of_gt hr)
  have hc2 : r ^ 2 * (r⁻¹) ^ 2 = 1 := by field_simp [ne_of_gt hr]
  have hci2 : (r⁻¹) ^ 2 * r ^ 2 = 1 := by simpa [mul_comm] using hc2
  have hc3 : r ^ 3 * (r⁻¹) ^ 3 = 1 := by field_simp [ne_of_gt hr]
  have hci3 : (r⁻¹) ^ 3 * r ^ 3 = 1 := by simpa [mul_comm] using hc3
  constructor
  · apply Prod.ext
    · change r ^ 2 * ((r⁻¹) ^ 2 * z.1) = z.1
      calc
        r ^ 2 * ((r⁻¹) ^ 2 * z.1) = (r ^ 2 * (r⁻¹) ^ 2) * z.1 := by ring
        _ = z.1 := by rw [hc2, one_mul]
    · apply WithLp.ofLp_injective 2
      change (r ^ 3 • ((r⁻¹) ^ 3 • WithLp.fst z.2),
        r • (r⁻¹ • WithLp.snd z.2)) = z.2.ofLp
      apply Prod.ext
      · change r ^ 3 • ((r⁻¹) ^ 3 • WithLp.fst z.2) = WithLp.fst z.2
        rw [smul_smul, hc3, one_smul]
      · change r • (r⁻¹ • WithLp.snd z.2) = WithLp.snd z.2
        rw [smul_smul, hc1, one_smul]
  · apply Prod.ext
    · change (r⁻¹) ^ 2 * (r ^ 2 * z.1) = z.1
      calc
        (r⁻¹) ^ 2 * (r ^ 2 * z.1) = ((r⁻¹) ^ 2 * r ^ 2) * z.1 := by ring
        _ = z.1 := by rw [hci2, one_mul]
    · apply WithLp.ofLp_injective 2
      change ((r⁻¹) ^ 3 • (r ^ 3 • WithLp.fst z.2),
        r⁻¹ • (r • WithLp.snd z.2)) = z.2.ofLp
      apply Prod.ext
      · change (r⁻¹) ^ 3 • (r ^ 3 • WithLp.fst z.2) = WithLp.fst z.2
        rw [smul_smul, hci3, one_smul]
      · change r⁻¹ • (r • WithLp.snd z.2) = WithLp.snd z.2
        rw [smul_smul, hci1, one_smul]

private theorem dilation_unit_subset {d : ℕ} (r : ℝ) (hr : 0 < r)
    (y : ℝ × GKEK.Phase d)
    (hy : y ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) :
    GKEK.kineticDilation r hr y ∈
      GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) := by
  simp only [GKEK.kineticCylinder, one_pow, zero_sub, GKEK.Phase.q,
    WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero, GKEK.Phase.p, smul_zero,
    WithLp.ofLp_snd, Set.mem_ofPred_eq, GKEK.kineticDilation,
    WithLp.toLp_fst, WithLp.toLp_snd] at hy ⊢
  rcases hy with ⟨ht, htime, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left ht (pow_pos hr 2)]
  · nlinarith [mul_le_mul_of_nonneg_left htime (le_of_lt (pow_pos hr 2))]
  · simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using
      (mul_lt_mul_of_pos_left hq (pow_pos hr 3))
  · simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using
      (mul_lt_mul_of_pos_left hp hr)




private theorem dilation_inv_unit {d : ℕ} (r : ℝ) (hr : 0 < r)
    (y : ℝ × GKEK.Phase d)
    (hy : y ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)) :
    GKEK.kineticDilation r⁻¹ (by positivity) y ∈
      GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) := by
  simp only [GKEK.kineticCylinder, zero_sub, GKEK.Phase.q, WithLp.ofLp_fst,
    GKEK.Phase.mk, sub_zero, GKEK.Phase.p, smul_zero, WithLp.ofLp_snd,
    Set.mem_ofPred_eq, one_pow, GKEK.kineticDilation, inv_pow,
    WithLp.toLp_fst, WithLp.toLp_snd] at hy ⊢
  rcases hy with ⟨ht, htime, hq, hp⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hri : 0 < r⁻¹ := inv_pos.mpr hr
  have hri2 : 0 < (r⁻¹) ^ 2 := pow_pos hri 2
  have hri3 : 0 < (r⁻¹) ^ 3 := pow_pos hri 3
  have hc2 : r ^ 2 * (r⁻¹) ^ 2 = 1 := by field_simp [ne_of_gt hr]
  have hc3 : r ^ 3 * (r⁻¹) ^ 3 = 1 := by field_simp [ne_of_gt hr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmul := mul_lt_mul_of_pos_right ht hri2
    have hInv : (r⁻¹) ^ 2 = (r ^ 2)⁻¹ := by rw [inv_pow]
    have hbound : -1 < y.1 * (r⁻¹) ^ 2 := by nlinarith [hc2, hmul]
    simpa [hInv, mul_comm] using hbound
  · have hmul := mul_le_mul_of_nonneg_right htime (le_of_lt hri2)
    have hInv : (r⁻¹) ^ 2 = (r ^ 2)⁻¹ := by rw [inv_pow]
    have hbound : y.1 * (r⁻¹) ^ 2 ≤ 0 := by nlinarith [hc2, hmul]
    simpa [hInv, mul_comm] using hbound
  · have hmul := mul_lt_mul_of_pos_left hq hri3
    have hInv : (r⁻¹) ^ 3 = (r ^ 3)⁻¹ := by rw [inv_pow]
    have hprod : (r ^ 3)⁻¹ * r ^ 3 = 1 := inv_mul_cancel₀ (ne_of_gt hr3)
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hInv, hprod] using hmul
  · have hmul := mul_lt_mul_of_pos_left hp hri
    have hprod : r⁻¹ * r = 1 := inv_mul_cancel₀ (ne_of_gt hr)
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hprod] using hmul

private theorem mul_inv_left {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd, smul_neg,
      add_neg_cancel_left, WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, WithLp.addEquiv_apply]
    apply Prod.ext
    · change (WithLp.fst z₀.2 +
          (-WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 + WithLp.fst z.2 +
            -(z.1 • WithLp.snd z₀.2)) +
          (-z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private theorem inverse_translate_central {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder r hr z₀) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z ∈
      GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) := by
  have hm := (GKEK.Internal.Regularity.groupLaw (GKEK.kolmogorovInv z₀) z).1
  rw [hm]
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, WithLp.ofLp_fst,
    GKEK.Phase.p, WithLp.ofLp_snd, Set.mem_ofPred_eq, zero_sub,
    GKEK.Phase.mk, sub_zero, smul_zero, GKEK.kolmogorovInv,
    smul_neg, lt_neg_add_iff_add_lt, add_neg_lt_iff_lt_add,
    neg_add_le_iff_le_add, add_zero, WithLp.toLp_fst,
    WithLp.toLp_snd] at hz ⊢
  rcases hz with ⟨ht, htime, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hcancel :
        -WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 + WithLp.fst z.2 +
          -(z.1 • WithLp.snd z₀.2) =
            WithLp.fst z.2 - WithLp.fst z₀.2 - (z.1 - z₀.1) • WithLp.snd z₀.2 := by module
    rw [hcancel]
    exact hq
  · have hcancel : -WithLp.snd z₀.2 + WithLp.snd z.2 =
        WithLp.snd z.2 - WithLp.snd z₀.2 := by module
    rw [hcancel]
    exact hp


private theorem translate_central_subset {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ y : ℝ × GKEK.Phase d)
    (hy : y ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)) :
    GKEK.kolmogorovMul z₀ y ∈ GKEK.kineticCylinder r hr z₀ := by
  have hm := (GKEK.Internal.Regularity.groupLaw z₀ y).1
  rw [hm]
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, WithLp.ofLp_fst,
    GKEK.Phase.p, WithLp.ofLp_snd, Set.mem_ofPred_eq, zero_sub,
    GKEK.Phase.mk, sub_zero, smul_zero,
    WithLp.toLp_fst, WithLp.toLp_snd] at hy ⊢
  rcases hy with ⟨ht, htime, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hcancel :
        WithLp.fst z₀.2 + WithLp.fst y.2 + y.1 • WithLp.snd z₀.2 -
          WithLp.fst z₀.2 - (z₀.1 + y.1 - z₀.1) • WithLp.snd z₀.2 =
            WithLp.fst y.2 := by module
    rw [hcancel]
    exact hq
  · simpa using hp




private def phaseDilationLinearMap {d : ℕ} (r : ℝ) :
    GKEK.Phase d →ₗ[ℝ] GKEK.Phase d :=
  let e : GKEK.Phase d ≃ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let g : (GKEK.Pos d × GKEK.Pos d) →ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    LinearMap.prodMap ((r ^ 3) • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
      (r • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)

private def dilationLinearMap {d : ℕ} (r : ℝ) :
    (ℝ × GKEK.Phase d) →ₗ[ℝ] (ℝ × GKEK.Phase d) :=
  LinearMap.prodMap ((r ^ 2) • (1 : ℝ →ₗ[ℝ] ℝ)) (phaseDilationLinearMap r)

private theorem phaseDilationLinearMap_apply {d : ℕ} (r : ℝ)
    (z : GKEK.Phase d) :
    phaseDilationLinearMap (d := d) r z =
      GKEK.Phase.mk (r ^ 3 • z.q) (r • z.p) := by
  simp [phaseDilationLinearMap, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem phaseDilationLinearMap_det {d : ℕ} (r : ℝ) :
    LinearMap.det (phaseDilationLinearMap (d := d) r) = (r ^ 3) ^ d * r ^ d := by
  let e : GKEK.Phase d ≃ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let g : (GKEK.Pos d × GKEK.Pos d) →ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    LinearMap.prodMap ((r ^ 3) • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
      (r • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
  have hconj :
      LinearMap.det (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) = LinearMap.det g := by
    simpa using (LinearMap.det_conj g e.symm)
  change LinearMap.det (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) = _
  rw [hconj, LinearMap.det_prodMap]
  simp [LinearMap.det_smul, GKEK.Pos]

private theorem dilationLinearMap_apply {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    dilationLinearMap (d := d) r z = GKEK.kineticDilation r hr z := by
  simp [dilationLinearMap, GKEK.kineticDilation, phaseDilationLinearMap_apply]

private theorem dilationLinearMap_det {d : ℕ} (r : ℝ) :
    LinearMap.det (dilationLinearMap (d := d) r) = r ^ (4 * d + 2) := by
  change LinearMap.det (LinearMap.prodMap ((r ^ 2) • (1 : ℝ →ₗ[ℝ] ℝ))
      (phaseDilationLinearMap (d := d) r)) = _
  rw [LinearMap.det_prodMap, phaseDilationLinearMap_det (d := d)]
  simp
  rw [← pow_mul]
  calc
    r ^ 2 * (r ^ (3 * d) * r ^ d) = r ^ 2 * r ^ (3 * d + d) := by
      rw [← pow_add]
    _ = r ^ (2 + (3 * d + d)) := by rw [← pow_add]
    _ = r ^ (4 * d + 2) := by congr 1; omega



private theorem cylinder_image {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ =
      GKEK.kolmogorovLeftTranslate z₀ ''
        (GKEK.kineticDilation r hr ''
          GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) := by
  ext z
  simp only [Set.mem_image]
  constructor
  · intro hz
    let u := GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z
    have hu : u ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) := by
      exact inverse_translate_central r hr z₀ z hz
    let y := GKEK.kineticDilation r⁻¹ (by positivity) u
    have hy : y ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
      exact dilation_inv_unit r hr u hu
    refine ⟨u, ⟨y, hy, ?_⟩, ?_⟩
    · exact (dilation_inv r hr u).1
    · simpa [GKEK.kolmogorovLeftTranslate, u] using mul_inv_left z₀ z
  · rintro ⟨u, ⟨y, hy, hδ⟩, hL⟩
    have hu : u ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) := by
      rw [← hδ]
      exact dilation_unit_subset r hr y hy
    have htranslated : GKEK.kolmogorovLeftTranslate z₀ u ∈
        GKEK.kineticCylinder r hr z₀ := by
      simpa [GKEK.kolmogorovLeftTranslate] using translate_central_subset r hr z₀ u hu
    rw [← hL]
    exact htranslated


private def leftTranslateSkew {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
  (z₀.1 + z.1, GKEK.Phase.mk (z₀.2.q + z.1 • z₀.2.p) z₀.2.p + z.2)

private theorem leftTranslate_eq_skew {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovLeftTranslate z₀ z = leftTranslateSkew z₀ z := by
  have hm := (GKEK.Internal.Regularity.groupLaw z₀ z).1
  rw [GKEK.kolmogorovLeftTranslate, hm]
  simp only [leftTranslateSkew, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_add]
    apply Prod.ext
    · change WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2 =
        (WithLp.fst z₀.2 + z.1 • WithLp.snd z₀.2) + WithLp.fst z.2
      module
    · rfl

private theorem leftTranslate_measurePreserving {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    MeasurePreserving (GKEK.kolmogorovLeftTranslate z₀) volume volume := by
  let g : ℝ → GKEK.Phase d → GKEK.Phase d := fun t x =>
    GKEK.Phase.mk (z₀.2.q + t • z₀.2.p) z₀.2.p + x
  let f : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    (z₀.1 + z.1, g z.1 z.2)
  have hprod : MeasurePreserving f
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))) := by
    refine MeasurePreserving.skew_product
      (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) z₀.1)
      (by
        change Measurable (Function.uncurry (fun (t : ℝ) (x : GKEK.Phase d) =>
          GKEK.Phase.mk (z₀.2.q + t • z₀.2.p) z₀.2.p + x))
        fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]) ?_
    exact Filter.Eventually.of_forall fun t =>
      (MeasureTheory.measurePreserving_add_left (volume : Measure (GKEK.Phase d))
        (GKEK.Phase.mk (z₀.2.q + t • z₀.2.p) z₀.2.p)).map_eq
  have hfun : GKEK.kolmogorovLeftTranslate z₀ = f := by
    funext z
    simpa [f, g, leftTranslateSkew] using leftTranslate_eq_skew z₀ z
  refine ⟨?_, ?_⟩
  · rw [hfun]
    change Measurable (fun z : ℝ × GKEK.Phase d =>
      (z₀.1 + z.1, GKEK.Phase.mk (z₀.2.q + z.1 • z₀.2.p) z₀.2.p + z.2))
    fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  · rw [MeasureTheory.Measure.volume_eq_prod, hfun]
    exact hprod.map_eq

private theorem inv_mul_left {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) (GKEK.kolmogorovMul z₀ z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd,
      neg_add_cancel_left, smul_neg]
    apply Prod.ext
    · change -WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 +
        (WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2) +
        -((z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private theorem leftTranslate_injective {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    Function.Injective (GKEK.kolmogorovLeftTranslate z₀) := by
  intro x y h
  have h' := congrArg (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)) h
  simpa [GKEK.kolmogorovLeftTranslate, inv_mul_left] using h'

private theorem kineticCylinder_measurableSet {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem dilation_image_volume {d : ℕ} (r : ℝ) (hr : 0 < r)
    (s : Set (ℝ × GKEK.Phase d)) :
    volume (GKEK.kineticDilation r hr '' s) =
      ENNReal.ofReal (r ^ (4 * d + 2)) * volume s := by
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))
  have hvol : (volume : Measure (ℝ × GKEK.Phase d)) = μ :=
    MeasureTheory.Measure.volume_eq_prod ℝ (GKEK.Phase d)
  set_option linter.style.haveILetI false in
  haveI instRegularityCylindersProductHaar : Measure.IsAddHaarMeasure μ := by
    dsimp [μ]
    infer_instance
  have hfun : (dilationLinearMap (d := d) r : (ℝ × GKEK.Phase d) → _ ) =
      GKEK.kineticDilation r hr := by
    funext z
    exact dilationLinearMap_apply r hr z
  calc
    volume (GKEK.kineticDilation r hr '' s) = μ (dilationLinearMap (d := d) r '' s) := by
      rw [hvol, ← hfun]
    _ = ENNReal.ofReal |LinearMap.det (dilationLinearMap (d := d) r)| * μ s :=
      Measure.addHaar_image_linearMap μ (dilationLinearMap (d := d) r) s
    _ = ENNReal.ofReal (r ^ (4 * d + 2)) * volume s := by
      rw [dilationLinearMap_det, abs_of_pos (pow_pos hr _), ← hvol]

private theorem cylinder_volume {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    volume (GKEK.kineticCylinder r hr z₀) =
      ENNReal.ofReal (r ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) : Set (ℝ × GKEK.Phase d)) := by
  have himage := cylinder_image r hr z₀
  have hpre : GKEK.kolmogorovLeftTranslate z₀ ⁻¹' GKEK.kineticCylinder r hr z₀ =
      GKEK.kineticDilation r hr ''
        GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) := by
    rw [himage]
    exact Set.preimage_image_eq _ (leftTranslate_injective z₀)
  have hmeasure := (leftTranslate_measurePreserving z₀).measure_preimage
    (kineticCylinder_measurableSet r hr z₀).nullMeasurableSet
  rw [hpre] at hmeasure
  calc
    volume (GKEK.kineticCylinder r hr z₀) =
        volume (GKEK.kineticDilation r hr ''
          GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) := hmeasure.symm
    _ = ENNReal.ofReal (r ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) :=
          dilation_image_volume r hr _




/-- The backward kinetic cylinders and their volume: kinetic dilation is a group automorphism, sends
the unit backward cylinder to the radius-`r` cylinder centered at `z₀`, and gives its homogeneous
volume formula. -/
theorem cylinders {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    (∀ z₁ z₂ : ℝ × GKEK.Phase d,
      GKEK.kineticDilation r hr (GKEK.kolmogorovMul z₁ z₂) =
        GKEK.kolmogorovMul (GKEK.kineticDilation r hr z₁)
          (GKEK.kineticDilation r hr z₂)) ∧
    ((∀ z : ℝ × GKEK.Phase d,
      GKEK.kineticDilation r hr (GKEK.kineticDilation r⁻¹ (by positivity) z) = z ∧
        GKEK.kineticDilation r⁻¹ (by positivity) (GKEK.kineticDilation r hr z) = z) ∧
      (GKEK.kineticCylinder r hr z₀ =
        GKEK.kolmogorovLeftTranslate z₀ ''
          (GKEK.kineticDilation r hr ''
            GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) ∧
        volume (GKEK.kineticCylinder r hr z₀) =
          ENNReal.ofReal (r ^ (4 * d + 2)) *
            volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)))) := by
  refine ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩
  · exact dilation_mul r hr
  · exact dilation_inv r hr
  · exact cylinder_image r hr z₀
  · exact cylinder_volume r hr z₀


end GKEK.Internal.Regularity

end
