/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid

/-! # Boundary-centered kinetic scaling -/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter
open scoped ENNReal ContDiff RealInnerProductSpace

namespace GKEK.Internal.Capacity

section Algebra

variable {d : ℕ}

private instance pbsPhaseBoundedSMul : IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance pbsPhaseContinuousSMul : ContinuousSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.continuousSMul

private instance pbsTimePhaseBoundedSMul : IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance pbsTimePhaseContinuousSMul : ContinuousSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.continuousSMul

@[simp] private theorem pbsMk_q (x y : GKEK.Pos d) : (GKEK.Phase.mk x y).q = x := rfl

@[simp] private theorem pbsMk_p (x y : GKEK.Pos d) : (GKEK.Phase.mk x y).p = y := rfl

private theorem pbsPhase_ext {z z' : GKEK.Phase d} (hq : z.q = z'.q) (hp : z.p = z'.p) :
    z = z' := by
  have : z = GKEK.Phase.mk z.q z.p := rfl
  have h' : z' = GKEK.Phase.mk z'.q z'.p := rfl
  rw [this, h', hq, hp]

private theorem pbsMk_eta (z : GKEK.Phase d) : GKEK.Phase.mk z.q z.p = z := rfl

@[simp] private theorem pbsMk_add (x y x' y' : GKEK.Pos d) :
    GKEK.Phase.mk x y + GKEK.Phase.mk x' y' = GKEK.Phase.mk (x + x') (y + y') := rfl

@[simp] private theorem pbsMk_smul (c : ℝ) (x y : GKEK.Pos d) :
    c • GKEK.Phase.mk x y = GKEK.Phase.mk (c • x) (c • y) := rfl

@[simp] private theorem pbsAdd_q (z z' : GKEK.Phase d) : (z + z').q = z.q + z'.q := rfl

@[simp] private theorem pbsAdd_p (z z' : GKEK.Phase d) : (z + z').p = z.p + z'.p := rfl

@[simp] private theorem pbsSmul_q (c : ℝ) (z : GKEK.Phase d) : (c • z).q = c • z.q := rfl

@[simp] private theorem pbsSmul_p (c : ℝ) (z : GKEK.Phase d) : (c • z).p = c • z.p := rfl

@[simp] private theorem pbsZero_q : (0 : GKEK.Phase d).q = 0 := rfl

@[simp] private theorem pbsZero_p : (0 : GKEK.Phase d).p = 0 := rfl

@[simp] private theorem pbsSub_q (z z' : GKEK.Phase d) : (z - z').q = z.q - z'.q := rfl

@[simp] private theorem pbsSub_p (z z' : GKEK.Phase d) : (z - z').p = z.p - z'.p := rfl

@[simp] private theorem pbsNeg_q (z : GKEK.Phase d) : (-z).q = -z.q := rfl

@[simp] private theorem pbsNeg_p (z : GKEK.Phase d) : (-z).p = -z.p := rfl

end Algebra

section Scaling

variable {d : ℕ}

/-- The linear part of the scaling map `(τ, ξ, η) ↦ (ℓ²τ, ℓ²τ b + ℓ³ξ, ℓη)`. -/
private def pbsLinFun (ℓ : ℝ) (b : GKEK.Pos d) (w : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (ℓ ^ 2 * w.1, GKEK.Phase.mk ((ℓ ^ 2 * w.1) • b + ℓ ^ 3 • w.2.q) (ℓ • w.2.p))

private def pbsLinInv (ℓ : ℝ) (b : GKEK.Pos d) (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (ℓ⁻¹ ^ 2 * z.1, GKEK.Phase.mk (ℓ⁻¹ ^ 3 • (z.2.q - z.1 • b)) (ℓ⁻¹ • z.2.p))

private def pbsLin {ℓ : ℝ} (hℓ : 0 < ℓ) (b : GKEK.Pos d) :
    (ℝ × GKEK.Phase d) ≃ₗ[ℝ] (ℝ × GKEK.Phase d) where
  toFun := pbsLinFun ℓ b
  map_add' w w' := by
    refine Prod.ext ?_ (pbsPhase_ext ?_ ?_)
    · simp [pbsLinFun]; ring
    · simp [pbsLinFun]; module
    · simp [pbsLinFun]
  map_smul' c w := by
    refine Prod.ext ?_ (pbsPhase_ext ?_ ?_)
    · simp [pbsLinFun]; ring
    · simp [pbsLinFun]; module
    · simp [pbsLinFun]; module
  invFun := pbsLinInv ℓ b
  left_inv w := by
    have hne : ℓ ≠ 0 := hℓ.ne'
    refine Prod.ext ?_ (pbsPhase_ext ?_ ?_)
    · change ℓ⁻¹ ^ 2 * (ℓ ^ 2 * w.1) = w.1
      field_simp
    · change ℓ⁻¹ ^ 3 • (((ℓ ^ 2 * w.1) • b + ℓ ^ 3 • w.2.q) - (ℓ ^ 2 * w.1) • b) = w.2.q
      rw [add_sub_cancel_left, smul_smul]
      have : ℓ⁻¹ ^ 3 * ℓ ^ 3 = 1 := by field_simp
      rw [this, one_smul]
    · change ℓ⁻¹ • (ℓ • w.2.p) = w.2.p
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  right_inv z := by
    have hne : ℓ ≠ 0 := hℓ.ne'
    refine Prod.ext ?_ (pbsPhase_ext ?_ ?_)
    · change ℓ ^ 2 * (ℓ⁻¹ ^ 2 * z.1) = z.1
      field_simp
    · change ((ℓ ^ 2 * (ℓ⁻¹ ^ 2 * z.1)) • b + ℓ ^ 3 • (ℓ⁻¹ ^ 3 • (z.2.q - z.1 • b))) = z.2.q
      have h2 : ℓ ^ 2 * (ℓ⁻¹ ^ 2 * z.1) = z.1 := by field_simp
      have h3 : ℓ ^ 3 * ℓ⁻¹ ^ 3 = 1 := by field_simp
      rw [h2, smul_smul, h3, one_smul]
      abel
    · change ℓ • (ℓ⁻¹ • z.2.p) = z.2.p
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- The continuous linear equivalence underlying the scaling. -/
private def pbsCLE {ℓ : ℝ} (hℓ : 0 < ℓ) (b : GKEK.Pos d) :
    (ℝ × GKEK.Phase d) ≃L[ℝ] (ℝ × GKEK.Phase d) :=
  (pbsLin hℓ b).toContinuousLinearEquiv

private theorem pbsCLE_apply {ℓ : ℝ} (hℓ : 0 < ℓ) (b : GKEK.Pos d) (w : ℝ × GKEK.Phase d) :
    pbsCLE hℓ b w =
      (ℓ ^ 2 * w.1, GKEK.Phase.mk ((ℓ ^ 2 * w.1) • b + ℓ ^ 3 • w.2.q) (ℓ • w.2.p)) := rfl

/-- The kinetic scaling map `Φ(τ, ξ, η) = (ℓ²τ, a + ℓ²τ b + ℓ³ξ, b + ℓη)` as a homeomorphism. -/
private def pbsΦ {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) :
    (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) :=
  (pbsCLE hℓ b).toHomeomorph.trans (Homeomorph.addLeft ((0 : ℝ), GKEK.Phase.mk a b))

private theorem pbsΦ_apply {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) (w : ℝ × GKEK.Phase d) :
    pbsΦ hℓ a b w =
      (ℓ ^ 2 * w.1, GKEK.Phase.mk (a + (ℓ ^ 2 * w.1) • b + ℓ ^ 3 • w.2.q) (b + ℓ • w.2.p)) := by
  refine Prod.ext ?_ (pbsPhase_ext ?_ ?_)
  · simp [pbsΦ, pbsCLE_apply]
  · simp [pbsΦ, pbsCLE_apply]
    abel
  · simp [pbsΦ, pbsCLE_apply]

private theorem pbsVolume_isAddHaar :
    (volume : Measure (ℝ × GKEK.Phase d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The scaling map pushes Lebesgue measure to a positive finite multiple of itself. -/
private theorem pbsΦ_map_volume {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧
      Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume := by
  have := pbsVolume_isAddHaar (d := d)
  have hdet : LinearMap.det ((pbsLin hℓ b : (ℝ × GKEK.Phase d) ≃ₗ[ℝ] _) :
      (ℝ × GKEK.Phase d) →ₗ[ℝ] (ℝ × GKEK.Phase d)) ≠ 0 :=
    (LinearEquiv.isUnit_det' (pbsLin hℓ b)).ne_zero
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (ℝ × GKEK.Phase d)) hdet
  refine ⟨ENNReal.ofReal |(LinearMap.det ((pbsLin hℓ b : (ℝ × GKEK.Phase d) ≃ₗ[ℝ] _) :
      (ℝ × GKEK.Phase d) →ₗ[ℝ] (ℝ × GKEK.Phase d)))⁻¹|, ?_, ENNReal.ofReal_ne_top, ?_⟩
  · simpa using hdet
  · have hΦ : (pbsΦ hℓ a b : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) =
        (fun x => ((0 : ℝ), GKEK.Phase.mk a b) + x) ∘ (pbsLin hℓ b) := rfl
    have hmeas : Measurable (pbsLin hℓ b : (ℝ × GKEK.Phase d) → ℝ × GKEK.Phase d) :=
      (pbsCLE hℓ b).continuous.measurable
    rw [hΦ, ← Measure.map_map (measurable_const_add _) hmeas]
    rw [show (pbsLin hℓ b : (ℝ × GKEK.Phase d) → ℝ × GKEK.Phase d) =
      ((pbsLin hℓ b : (ℝ × GKEK.Phase d) ≃ₗ[ℝ] _) : (ℝ × GKEK.Phase d) →ₗ[ℝ] _) from rfl, h1,
      Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self]
    exact (measurable_const_add _).aemeasurable

private theorem pbsΦ_restrict_map {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {κ : ℝ≥0∞}
    (hκ : Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    (T : Set (ℝ × GKEK.Phase d)) :
    (volume.restrict (pbsΦ hℓ a b ⁻¹' T)).map (pbsΦ hℓ a b) = κ • volume.restrict T := by
  rw [← (pbsΦ hℓ a b).measurableEmbedding.restrict_map, hκ, Measure.restrict_smul]

private theorem pbsAe_comp {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0)
    (hκ : Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    {T : Set (ℝ × GKEK.Phase d)} {P : ℝ × GKEK.Phase d → Prop}
    (h : ∀ᵐ z ∂(volume.restrict T), P z) :
    ∀ᵐ w ∂(volume.restrict (pbsΦ hℓ a b ⁻¹' T)), P (pbsΦ hℓ a b w) := by
  have h' : ∀ᵐ z ∂((volume.restrict (pbsΦ hℓ a b ⁻¹' T)).map (pbsΦ hℓ a b)), P z := by
    rw [pbsΦ_restrict_map hℓ a b hκ T, Measure.ae_ennreal_smul_measure_eq hκ0]
    exact h
  exact ((pbsΦ hℓ a b).measurableEmbedding.ae_map_iff).1 h'

private theorem pbsMemLp_comp {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {κ : ℝ≥0∞} (hκt : κ ≠ ⊤)
    (hκ : Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    {E : Type*} [NormedAddCommGroup E] {g : ℝ × GKEK.Phase d → E} {p : ℝ≥0∞}
    {T : Set (ℝ × GKEK.Phase d)} (h : MemLp g p (volume.restrict T)) :
    MemLp (fun w => g (pbsΦ hℓ a b w)) p (volume.restrict (pbsΦ hℓ a b ⁻¹' T)) := by
  have h' : MemLp g p ((volume.restrict (pbsΦ hℓ a b ⁻¹' T)).map (pbsΦ hℓ a b)) := by
    rw [pbsΦ_restrict_map hℓ a b hκ T]
    exact h.smul_measure hκt
  exact ((pbsΦ hℓ a b).measurableEmbedding.memLp_map_measure_iff).1 h'

private theorem pbsAeSM_comp {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {κ : ℝ≥0∞}
    (hκ : Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    {E : Type*} [NormedAddCommGroup E] {g : ℝ × GKEK.Phase d → E}
    {T : Set (ℝ × GKEK.Phase d)} (h : AEStronglyMeasurable g (volume.restrict T)) :
    AEStronglyMeasurable (fun w => g (pbsΦ hℓ a b w)) (volume.restrict (pbsΦ hℓ a b ⁻¹' T)) := by
  have h' : AEStronglyMeasurable g ((volume.restrict (pbsΦ hℓ a b ⁻¹' T)).map (pbsΦ hℓ a b)) := by
    rw [pbsΦ_restrict_map hℓ a b hκ T]
    exact h.smul_measure κ
  exact ((pbsΦ hℓ a b).measurableEmbedding.aestronglyMeasurable_map_iff).1 h'

private theorem pbsIntegral_comp {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {κ : ℝ≥0∞}
    (hκ : Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    (g : ℝ × GKEK.Phase d → ℝ) (T : Set (ℝ × GKEK.Phase d)) :
    ∫ w in pbsΦ hℓ a b ⁻¹' T, g (pbsΦ hℓ a b w) = κ.toReal * ∫ z in T, g z := by
  rw [← (pbsΦ hℓ a b).measurableEmbedding.setIntegral_map g T, hκ, Measure.restrict_smul,
    integral_smul_measure, smul_eq_mul]

end Scaling

section Derivatives

variable {d : ℕ}

/-- The time--phase vector `(t, (v, w))`. -/
private def pbsVec (t : ℝ) (v w : GKEK.Pos d) : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk v w)

/-- The continuous linear equivalence `Phase.mk`. -/
private def pbsMkCLE (d : ℕ) : (GKEK.Pos d × GKEK.Pos d) ≃L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm

private theorem pbsMkCLE_apply (x y : GKEK.Pos d) : pbsMkCLE d (x, y) = GKEK.Phase.mk x y := rfl

/-- The linear embedding `v ↦ (0, (v, 0))` of position increments. -/
private def pbsInQ (d : ℕ) : GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod
    ((pbsMkCLE d : (GKEK.Pos d × GKEK.Pos d) →L[ℝ] GKEK.Phase d).comp
      (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d)))

/-- The linear embedding `v ↦ (0, (0, v))` of momentum increments. -/
private def pbsInP (d : ℕ) : GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod
    ((pbsMkCLE d : (GKEK.Pos d × GKEK.Pos d) →L[ℝ] GKEK.Phase d).comp
      (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d)))

private theorem pbsInQ_apply (v : GKEK.Pos d) : pbsInQ d v = pbsVec 0 v 0 := rfl

private theorem pbsInP_apply (v : GKEK.Pos d) : pbsInP d v = pbsVec 0 0 v := rfl

private theorem pbsFderiv_comp_affine {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ)
    (c : ℝ × GKEK.Phase d) (L : GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d) (x v : GKEK.Pos d) :
    fderiv ℝ (fun y => φ (c + L y)) x v = fderiv ℝ φ (c + L x) (L v) := by
  have h1 : HasFDerivAt (fun y => c + L y) L x := L.hasFDerivAt.const_add c
  have h2 := (hφ (c + L x)).hasFDerivAt.comp x h1
  exact congrArg (fun T => T v) h2.fderiv

private theorem pbsDT_eq {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ)
    (z : ℝ × GKEK.Phase d) : GKEK.dT φ z = fderiv ℝ φ z (pbsVec 1 0 0) := by
  unfold GKEK.dT
  have h1 : HasDerivAt (fun t : ℝ => (t, z.2)) (pbsVec 1 0 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact ((hφ (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.1 h1).deriv

private theorem pbsPoint_q (z : ℝ × GKEK.Phase d) :
    ((z.1, GKEK.Phase.mk 0 z.2.p) + pbsInQ d z.2.q : ℝ × GKEK.Phase d) = z := by
  refine Prod.ext (by simp [pbsInQ_apply, pbsVec]) (pbsPhase_ext ?_ ?_) <;>
    simp [pbsInQ_apply, pbsVec]

private theorem pbsPoint_p (z : ℝ × GKEK.Phase d) :
    ((z.1, GKEK.Phase.mk z.2.q 0) + pbsInP d z.2.p : ℝ × GKEK.Phase d) = z := by
  refine Prod.ext (by simp [pbsInP_apply, pbsVec]) (pbsPhase_ext ?_ ?_) <;>
    simp [pbsInP_apply, pbsVec]

private theorem pbsSliceQ (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) =
      fun y => φ ((z.1, GKEK.Phase.mk 0 z.2.p) + pbsInQ d y) := by
  funext q
  congr 1
  refine Prod.ext (by simp [pbsInQ_apply, pbsVec]) (pbsPhase_ext ?_ ?_) <;>
    simp [pbsInQ_apply, pbsVec]

private theorem pbsSliceP (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) =
      fun y => φ ((z.1, GKEK.Phase.mk z.2.q 0) + pbsInP d y) := by
  funext q
  congr 1
  refine Prod.ext (by simp [pbsInP_apply, pbsVec]) (pbsPhase_ext ?_ ?_) <;>
    simp [pbsInP_apply, pbsVec]

private theorem pbsInner_gradQ {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ)
    (z : ℝ × GKEK.Phase d) (v : GKEK.Pos d) :
    ⟪v, GKEK.gradQ φ z⟫ = fderiv ℝ φ z (pbsVec 0 v 0) := by
  unfold GKEK.gradQ
  rw [inner_gradient_right]
  simp only [RCLike.conj_to_real]
  rw [pbsSliceQ, pbsFderiv_comp_affine hφ, pbsPoint_q]
  rfl

private theorem pbsInner_gradP {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ)
    (z : ℝ × GKEK.Phase d) (v : GKEK.Pos d) :
    ⟪v, GKEK.gradP φ z⟫ = fderiv ℝ φ z (pbsVec 0 0 v) := by
  unfold GKEK.gradP
  rw [inner_gradient_right]
  simp only [RCLike.conj_to_real]
  rw [pbsSliceP, pbsFderiv_comp_affine hφ, pbsPoint_p]
  rfl

private theorem pbsMomPartial_eq {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial φ i z =
      fderiv ℝ φ z (pbsVec 0 0 (EuclideanSpace.single i 1)) := by
  unfold GKEK.spacetimeMomentumPartial
  rw [pbsSliceP, pbsFderiv_comp_affine hφ, pbsPoint_p]
  rfl

private theorem pbsVec_decomp (t : ℝ) (v w : GKEK.Pos d) :
    pbsVec t v w = t • pbsVec 1 0 0 + pbsVec 0 v 0 + pbsVec 0 0 w := by
  refine Prod.ext (by simp [pbsVec]) (pbsPhase_ext ?_ ?_) <;> simp [pbsVec]

private theorem pbsVecQ_add (v v' : GKEK.Pos d) :
    pbsVec 0 (v + v') 0 = pbsVec 0 v 0 + pbsVec 0 v' 0 := by
  refine Prod.ext (by simp [pbsVec]) (pbsPhase_ext ?_ ?_) <;> simp [pbsVec]

private theorem pbsVecQ_smul (c : ℝ) (v : GKEK.Pos d) :
    pbsVec 0 (c • v) 0 = c • pbsVec 0 v 0 := by
  refine Prod.ext (by simp [pbsVec]) (pbsPhase_ext ?_ ?_) <;> simp [pbsVec]

private theorem pbsVecP_add (v v' : GKEK.Pos d) :
    pbsVec 0 0 (v + v') = pbsVec 0 0 v + pbsVec 0 0 v' := by
  refine Prod.ext (by simp [pbsVec]) (pbsPhase_ext ?_ ?_) <;> simp [pbsVec]

private theorem pbsVecP_smul (c : ℝ) (v : GKEK.Pos d) :
    pbsVec 0 0 (c • v) = c • pbsVec 0 0 v := by
  refine Prod.ext (by simp [pbsVec]) (pbsPhase_ext ?_ ?_) <;> simp [pbsVec]

private theorem pbsD_decomp (D : (ℝ × GKEK.Phase d) →L[ℝ] ℝ) (t : ℝ) (v w : GKEK.Pos d) :
    D (pbsVec t v w) = t * D (pbsVec 1 0 0) + D (pbsVec 0 v 0) + D (pbsVec 0 0 w) := by
  rw [pbsVec_decomp, map_add, map_add, map_smul, smul_eq_mul]

private theorem pbsFderiv_comp_Φ {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d)
    {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ) (w : ℝ × GKEK.Phase d) :
    fderiv ℝ (fun x => φ (pbsΦ hℓ a b x)) w =
      (fderiv ℝ φ (pbsΦ hℓ a b w)).comp (pbsCLE hℓ b : (ℝ × GKEK.Phase d) →L[ℝ] _) := by
  have h1 : HasFDerivAt (fun x => pbsΦ hℓ a b x) (pbsCLE hℓ b : (ℝ × GKEK.Phase d) →L[ℝ] _) w :=
    (pbsCLE hℓ b).hasFDerivAt.const_add ((0 : ℝ), GKEK.Phase.mk a b)
  exact ((hφ (pbsΦ hℓ a b w)).hasFDerivAt.comp w h1).fderiv

private theorem pbsΦ_differentiable {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d)
    {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ) :
    Differentiable ℝ (fun x => φ (pbsΦ hℓ a b x)) := fun w =>
  (hφ (pbsΦ hℓ a b w)).comp w
    (((pbsCLE hℓ b).hasFDerivAt.const_add ((0 : ℝ), GKEK.Phase.mk a b)).differentiableAt)

private theorem pbsCLE_vec_T {ℓ : ℝ} (hℓ : 0 < ℓ) (b : GKEK.Pos d) :
    pbsCLE hℓ b (pbsVec 1 0 0) = ℓ ^ 2 • pbsVec 1 0 0 + ℓ ^ 2 • pbsVec 0 b 0 := by
  rw [pbsCLE_apply]
  refine Prod.ext (by simp [pbsVec]) (pbsPhase_ext ?_ ?_) <;> simp [pbsVec]

private theorem pbsCLE_vec_Q {ℓ : ℝ} (hℓ : 0 < ℓ) (b v : GKEK.Pos d) :
    pbsCLE hℓ b (pbsVec 0 v 0) = ℓ ^ 3 • pbsVec 0 v 0 := by
  rw [pbsCLE_apply]
  refine Prod.ext (by simp [pbsVec]) (pbsPhase_ext ?_ ?_) <;> simp [pbsVec]

private theorem pbsCLE_vec_P {ℓ : ℝ} (hℓ : 0 < ℓ) (b v : GKEK.Pos d) :
    pbsCLE hℓ b (pbsVec 0 0 v) = ℓ • pbsVec 0 0 v := by
  rw [pbsCLE_apply]
  refine Prod.ext (by simp [pbsVec]) (pbsPhase_ext ?_ ?_) <;> simp [pbsVec]

private theorem pbsComp_T {ℓ : ℝ} (hℓ : 0 < ℓ) (b : GKEK.Pos d) (D : (ℝ × GKEK.Phase d) →L[ℝ] ℝ) :
    (D.comp (pbsCLE hℓ b : (ℝ × GKEK.Phase d) →L[ℝ] _)) (pbsVec 1 0 0) =
      ℓ ^ 2 * D (pbsVec 1 0 0) + ℓ ^ 2 * D (pbsVec 0 b 0) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, pbsCLE_vec_T, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem pbsComp_Q {ℓ : ℝ} (hℓ : 0 < ℓ) (b v : GKEK.Pos d)
    (D : (ℝ × GKEK.Phase d) →L[ℝ] ℝ) :
    (D.comp (pbsCLE hℓ b : (ℝ × GKEK.Phase d) →L[ℝ] _)) (pbsVec 0 v 0) =
      ℓ ^ 3 * D (pbsVec 0 v 0) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, pbsCLE_vec_Q, map_smul,
    smul_eq_mul]

private theorem pbsComp_P {ℓ : ℝ} (hℓ : 0 < ℓ) (b v : GKEK.Pos d)
    (D : (ℝ × GKEK.Phase d) →L[ℝ] ℝ) :
    (D.comp (pbsCLE hℓ b : (ℝ × GKEK.Phase d) →L[ℝ] _)) (pbsVec 0 0 v) =
      ℓ * D (pbsVec 0 0 v) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, pbsCLE_vec_P, map_smul,
    smul_eq_mul]

private theorem pbsKT_comp {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d)
    {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ) (w : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun x => φ (pbsΦ hℓ a b x)) w =
      ℓ ^ 2 * GKEK.kineticTransport φ (pbsΦ hℓ a b w) := by
  have hψ := pbsΦ_differentiable hℓ a b hφ
  unfold GKEK.kineticTransport
  rw [pbsDT_eq hψ, pbsInner_gradQ hψ, pbsDT_eq hφ, pbsInner_gradQ hφ, pbsFderiv_comp_Φ hℓ a b hφ,
    pbsComp_T, pbsComp_Q, pbsΦ_apply]
  simp only [pbsMk_p]
  rw [pbsVecQ_add, pbsVecQ_smul, map_add, map_smul, smul_eq_mul]
  ring

private theorem pbsGradP_comp {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d)
    {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ) (w : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun x => φ (pbsΦ hℓ a b x)) w = ℓ • GKEK.gradP φ (pbsΦ hℓ a b w) := by
  have hψ := pbsΦ_differentiable hℓ a b hφ
  refine ext_inner_left ℝ fun v => ?_
  rw [inner_smul_right, pbsInner_gradP hψ, pbsInner_gradP hφ, pbsFderiv_comp_Φ hℓ a b hφ,
    pbsComp_P]

private theorem pbsMomPartial_comp {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d)
    {φ : ℝ × GKEK.Phase d → ℝ} (hφ : Differentiable ℝ φ) (i : Fin d) (w : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial (fun x => φ (pbsΦ hℓ a b x)) i w =
      ℓ * GKEK.spacetimeMomentumPartial φ i (pbsΦ hℓ a b w) := by
  have hψ := pbsΦ_differentiable hℓ a b hφ
  rw [pbsMomPartial_eq hψ, pbsMomPartial_eq hφ, pbsFderiv_comp_Φ hℓ a b hφ, pbsComp_P]

private theorem pbsFderiv_eq_zero {ψ : ℝ × GKEK.Phase d → ℝ} {w : ℝ × GKEK.Phase d}
    (hw : w ∉ tsupport ψ) : fderiv ℝ ψ w = 0 := by
  by_contra h
  exact hw (support_fderiv_subset ℝ (Function.mem_support.2 h))

private theorem pbsKT_zero {ψ : ℝ × GKEK.Phase d → ℝ} (hψ : Differentiable ℝ ψ)
    {w : ℝ × GKEK.Phase d} (hw : w ∉ tsupport ψ) : GKEK.kineticTransport ψ w = 0 := by
  unfold GKEK.kineticTransport
  rw [pbsDT_eq hψ, pbsInner_gradQ hψ, pbsFderiv_eq_zero hw]
  simp

private theorem pbsGradP_zero {ψ : ℝ × GKEK.Phase d → ℝ} (hψ : Differentiable ℝ ψ)
    {w : ℝ × GKEK.Phase d} (hw : w ∉ tsupport ψ) : GKEK.gradP ψ w = 0 := by
  refine ext_inner_left ℝ fun v => ?_
  rw [pbsInner_gradP hψ, pbsFderiv_eq_zero hw]
  simp

private theorem pbsMomPartial_zero {ψ : ℝ × GKEK.Phase d → ℝ} (hψ : Differentiable ℝ ψ)
    (i : Fin d) {w : ℝ × GKEK.Phase d} (hw : w ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i w = 0 := by
  rw [pbsMomPartial_eq hψ, pbsFderiv_eq_zero hw]
  simp

end Derivatives

section Geometry

variable {d : ℕ}

private theorem pbsContinuous_q : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
  (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd

private theorem pbsContinuous_p : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
  (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd

private theorem pbsIsOpen_openCyl (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have h1 : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp
      ((pbsContinuous_q.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const))) continuous_const
  have h4 : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r} :=
    isOpen_lt (continuous_norm.comp (pbsContinuous_p.sub continuous_const)) continuous_const
  exact (h1.inter (h2.inter (h3.inter h4)))

private theorem pbsMem_cyl {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {R : ℝ} (hR : 0 < R)
    (h4 : 4 * ℓ ≤ R) {w : ℝ × GKEK.Phase d}
    (hw : w ∈ GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))) :
    pbsΦ hℓ a b w ∈ GKEK.kineticCylinder R hR (0, GKEK.Phase.mk a b) := by
  obtain ⟨h1, h2, h3, h4'⟩ := hw
  simp only [zero_sub, pbsZero_q, pbsZero_p, sub_zero, smul_zero] at h1 h2 h3 h4'
  rw [pbsΦ_apply]
  have hR2 : (4 * ℓ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  have hR3 : (4 * ℓ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [zero_sub]
    nlinarith [sq_nonneg ℓ, mul_pos hℓ hℓ]
  · nlinarith [sq_nonneg ℓ]
  · simp only [pbsMk_q, pbsMk_p, sub_zero]
    have : a + (ℓ ^ 2 * w.1) • b + ℓ ^ 3 • w.2.q - a - (ℓ ^ 2 * w.1) • b = ℓ ^ 3 • w.2.q := by
      abel
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ℓ ^ 3 * ‖w.2.q‖ < ℓ ^ 3 * 4 ^ 3 := by gcongr
      _ = (4 * ℓ) ^ 3 := by ring
      _ ≤ R ^ 3 := hR3
  · simp only [pbsMk_p]
    have : b + ℓ • w.2.p - b = ℓ • w.2.p := by abel
    rw [this, norm_smul, Real.norm_of_nonneg hℓ.le]
    nlinarith

private theorem pbsMem_openCyl {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {R : ℝ} (hR : 0 < R)
    (h4 : 4 * ℓ ≤ R) {w : ℝ × GKEK.Phase d}
    (hw : w ∈ GKEK.kineticOpenCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))) :
    pbsΦ hℓ a b w ∈ GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk a b) := by
  obtain ⟨h1, h2, h3, h4'⟩ := hw
  simp only [zero_sub, pbsZero_q, pbsZero_p, sub_zero, smul_zero] at h1 h2 h3 h4'
  rw [pbsΦ_apply]
  have hR2 : (4 * ℓ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  have hR3 : (4 * ℓ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [zero_sub]
    nlinarith [sq_nonneg ℓ, mul_pos hℓ hℓ]
  · nlinarith [sq_nonneg ℓ, mul_pos hℓ hℓ]
  · simp only [pbsMk_q, pbsMk_p, sub_zero]
    have : a + (ℓ ^ 2 * w.1) • b + ℓ ^ 3 • w.2.q - a - (ℓ ^ 2 * w.1) • b = ℓ ^ 3 • w.2.q := by
      abel
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ℓ ^ 3 * ‖w.2.q‖ < ℓ ^ 3 * 4 ^ 3 := by gcongr
      _ = (4 * ℓ) ^ 3 := by ring
      _ ≤ R ^ 3 := hR3
  · simp only [pbsMk_p]
    have : b + ℓ • w.2.p - b = ℓ • w.2.p := by abel
    rw [this, norm_smul, Real.norm_of_nonneg hℓ.le]
    nlinarith

private theorem pbsΦ_symm_contDiff {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) :
    ContDiff ℝ ∞ (pbsΦ hℓ a b).symm := by
  have : (pbsΦ hℓ a b).symm =
      fun z => (pbsCLE hℓ b).symm (-((0 : ℝ), GKEK.Phase.mk a b) + z) := rfl
  rw [this]
  exact (pbsCLE hℓ b).symm.contDiff.comp (contDiff_const.add contDiff_id)

/-- Pull back a scaled test function to the original cylinder. -/
private theorem pbsTest_pullback {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {R : ℝ} (hR : 0 < R)
    (h4 : 4 * ℓ ≤ R) {ψ : ℝ × GKEK.Phase d → ℝ} (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hsupp : tsupport ψ ⊆ GKEK.kineticOpenCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))) :
    ∃ φ : ℝ × GKEK.Phase d → ℝ, GKEK.IsSmoothCompactTimePhaseTest φ ∧
      tsupport φ ⊆ GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk a b) ∧
      ((∀ z, 0 ≤ ψ z) → ∀ z, 0 ≤ φ z) ∧ ∀ w, ψ w = φ (pbsΦ hℓ a b w) := by
  refine ⟨fun z => ψ ((pbsΦ hℓ a b).symm z), ⟨?_, ?_⟩, ?_, fun h z => h _, ?_⟩
  · exact hψ.1.comp (pbsΦ_symm_contDiff hℓ a b)
  · exact hψ.2.comp_homeomorph (pbsΦ hℓ a b).symm
  · intro z hz
    have hz' : z ∈ (pbsΦ hℓ a b).symm ⁻¹' tsupport ψ := by
      rw [← tsupport_comp_eq_preimage ψ (pbsΦ hℓ a b).symm]
      exact hz
    have h1 := hsupp hz'
    have := pbsMem_openCyl hℓ a b hR h4 h1
    simpa using this
  · intro w
    simp

private theorem pbsSetIntegral_transfer {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {κ : ℝ≥0∞}
    (hκ0 : κ ≠ 0) (hκt : κ ≠ ⊤)
    (hκ : Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    {S V : Set (ℝ × GKEK.Phase d)} (hS : IsOpen S) (hVS : V ⊆ pbsΦ hℓ a b ⁻¹' S)
    (X Y : ℝ × GKEK.Phase d → ℝ) (c : ℝ) (hXY : ∀ w, X (pbsΦ hℓ a b w) = c * Y w)
    (hY : ∀ w, w ∉ V → Y w = 0) :
    ∫ z in S, X z = κ.toReal⁻¹ * (c * ∫ w in V, Y w) := by
  have hK : 0 < κ.toReal := ENNReal.toReal_pos hκ0 hκt
  have h1 := pbsIntegral_comp hℓ a b hκ X S
  have hmeas : MeasurableSet (pbsΦ hℓ a b ⁻¹' S) :=
    (hS.preimage (pbsΦ hℓ a b).continuous).measurableSet
  have h2 : ∫ w in pbsΦ hℓ a b ⁻¹' S, X (pbsΦ hℓ a b w) = c * ∫ w in V, Y w := by
    simp_rw [hXY]
    rw [integral_const_mul,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hVS (fun w hw => hY w hw.2)]
  rw [h2] at h1
  rw [h1]
  field_simp

private theorem pbsTest_differentiable {ψ : ℝ × GKEK.Phase d → ℝ}
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) : Differentiable ℝ ψ :=
  hψ.1.differentiable (by simp)

private theorem pbsWeakGradient_transfer {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {R : ℝ}
    (hR : 0 < R) (h4 : 4 * ℓ ≤ R) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0) (hκt : κ ≠ ⊤)
    (hκ : Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    {u : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk a b)) u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d)))
      (fun w => u (pbsΦ hℓ a b w)) (fun w => ℓ • G (pbsΦ hℓ a b w)) := by
  obtain ⟨hS, hGm, huL, hGL, hweak⟩ := h
  have hVS : GKEK.kineticOpenCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d)) ⊆
      pbsΦ hℓ a b ⁻¹' GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk a b) :=
    fun w hw => pbsMem_openCyl hℓ a b hR h4 hw
  refine ⟨pbsIsOpen_openCyl _ _ _, ?_, ?_, ?_, ?_⟩
  · exact ((pbsAeSM_comp hℓ a b hκ hGm).mono_measure
      (Measure.restrict_mono hVS le_rfl)).const_smul ℓ
  · intro K hK hKV
    have hK' : IsCompact (pbsΦ hℓ a b '' K) := hK.image (pbsΦ hℓ a b).continuous
    have hsub : pbsΦ hℓ a b '' K ⊆ GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk a b) := by
      rintro _ ⟨w, hw, rfl⟩
      exact pbsMem_openCyl hℓ a b hR h4 (hKV hw)
    exact (pbsMemLp_comp hℓ a b hκt hκ (huL _ hK' hsub)).mono_measure
      (Measure.restrict_mono (Set.subset_preimage_image _ _) le_rfl)
  · intro K hK hKV
    have hK' : IsCompact (pbsΦ hℓ a b '' K) := hK.image (pbsΦ hℓ a b).continuous
    have hsub : pbsΦ hℓ a b '' K ⊆ GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk a b) := by
      rintro _ ⟨w, hw, rfl⟩
      exact pbsMem_openCyl hℓ a b hR h4 (hKV hw)
    exact ((pbsMemLp_comp hℓ a b hκt hκ (hGL _ hK' hsub)).mono_measure
      (Measure.restrict_mono (Set.subset_preimage_image _ _) le_rfl)).const_smul ℓ
  · intro ψ hψ hsupp i
    obtain ⟨φ, hφ, hφsupp, -, hψφ⟩ := pbsTest_pullback hℓ a b hR h4 hψ hsupp
    have hφd := pbsTest_differentiable hφ
    have hψd := pbsTest_differentiable hψ
    have horig := hweak φ hφ hφsupp i
    have hψfun : ψ = fun w => φ (pbsΦ hℓ a b w) := funext hψφ
    have hvan : ∀ w, w ∉ GKEK.kineticOpenCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d)) →
        w ∉ tsupport ψ := fun w hw hw' => hw (hsupp hw')
    have e1 := pbsSetIntegral_transfer hℓ a b hκ0 hκt hκ hS hVS
      (fun z => u z * GKEK.spacetimeMomentumPartial φ i z)
      (fun w => u (pbsΦ hℓ a b w) * GKEK.spacetimeMomentumPartial ψ i w) ℓ⁻¹
      (fun w => by
        have := pbsMomPartial_comp hℓ a b hφd i w
        rw [← hψfun] at this
        simp only [this]
        field_simp)
      (fun w hw => by rw [pbsMomPartial_zero hψd i (hvan w hw), mul_zero])
    have e2 := pbsSetIntegral_transfer hℓ a b hκ0 hκt hκ hS hVS
      (fun z => G z i * φ z)
      (fun w => (ℓ • G (pbsΦ hℓ a b w)) i * ψ w) ℓ⁻¹
      (fun w => by
        rw [hψφ w]
        simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp)
      (fun w hw => by rw [image_eq_zero_of_notMem_tsupport (hvan w hw), mul_zero])
    rw [e1, e2] at horig
    have hK : 0 < κ.toReal := ENNReal.toReal_pos hκ0 hκt
    simp only []
    field_simp at horig
    linarith

private theorem pbsSubsolution_transfer {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {R : ℝ}
    (hR : 0 < R) (h4 : 4 * ℓ ≤ R) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0) (hκt : κ ≠ ⊤)
    (hκ : Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    (c : ℝ) {B : ℝ × GKEK.Phase d → GKEK.Pos d} {u : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h : GKEK.WeakSubsolutionWithGradient (GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk a b))
      (fun _ => c • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0) u G) :
    GKEK.WeakSubsolutionWithGradient
      (GKEK.kineticOpenCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d)))
      (fun _ => c • ContinuousLinearMap.id ℝ (GKEK.Pos d))
      (fun w => ℓ • B (pbsΦ hℓ a b w)) (fun _ => 0)
      (fun w => u (pbsΦ hℓ a b w)) (fun w => ℓ • G (pbsΦ hℓ a b w)) := by
  refine ⟨pbsWeakGradient_transfer hℓ a b hR h4 hκ0 hκt hκ h.1, ?_⟩
  intro ψ hψ hsupp hnn
  have hS := h.1.1
  have hVS : GKEK.kineticOpenCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d)) ⊆
      pbsΦ hℓ a b ⁻¹' GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk a b) :=
    fun w hw => pbsMem_openCyl hℓ a b hR h4 hw
  obtain ⟨φ, hφ, hφsupp, hpos, hψφ⟩ := pbsTest_pullback hℓ a b hR h4 hψ hsupp
  have hφd := pbsTest_differentiable hφ
  have hψd := pbsTest_differentiable hψ
  have horig := h.2 φ hφ hφsupp (hpos hnn)
  have hψfun : ψ = fun w => φ (pbsΦ hℓ a b w) := funext hψφ
  have hvan : ∀ w, w ∉ GKEK.kineticOpenCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d)) →
      w ∉ tsupport ψ := fun w hw hw' => hw (hsupp hw')
  have e1 := pbsSetIntegral_transfer hℓ a b hκ0 hκt hκ hS hVS
    (fun z => u z * GKEK.kineticTransport φ z)
    (fun w => u (pbsΦ hℓ a b w) * GKEK.kineticTransport ψ w) (ℓ ^ 2)⁻¹
    (fun w => by
      have := pbsKT_comp hℓ a b hφd w
      rw [← hψfun] at this
      simp only [this]
      field_simp)
    (fun w hw => by rw [pbsKT_zero hψd (hvan w hw), mul_zero])
  have e2 := pbsSetIntegral_transfer hℓ a b hκ0 hκt hκ hS hVS
    (fun z => inner ℝ ((c • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z)) (GKEK.gradP φ z))
    (fun w => inner ℝ ((c • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (ℓ • G (pbsΦ hℓ a b w)))
      (GKEK.gradP ψ w)) (ℓ ^ 2)⁻¹
    (fun w => by
      have := pbsGradP_comp hℓ a b hφd w
      rw [← hψfun] at this
      simp only [this, smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      field_simp)
    (fun w hw => by rw [pbsGradP_zero hψd (hvan w hw)]; simp)
  have e3 := pbsSetIntegral_transfer hℓ a b hκ0 hκt hκ hS hVS
    (fun z => (inner ℝ (B z) (G z) + (0 : ℝ)) * φ z)
    (fun w => (inner ℝ (ℓ • B (pbsΦ hℓ a b w)) (ℓ • G (pbsΦ hℓ a b w)) + (0 : ℝ)) * ψ w)
    (ℓ ^ 2)⁻¹
    (fun w => by
      rw [hψφ w]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      field_simp
      ring)
    (fun w hw => by rw [image_eq_zero_of_notMem_tsupport (hvan w hw), mul_zero])
  simp only [] at horig ⊢
  rw [e1, e2, e3] at horig
  have hK : 0 < κ.toReal := ENNReal.toReal_pos hκ0 hκt
  have hm : 0 < κ.toReal⁻¹ * (ℓ ^ 2)⁻¹ := by positivity
  refine le_of_mul_le_mul_left ?_ hm
  nlinarith [horig]

private theorem pbsClass_transfer {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : GKEK.Pos d) {R : ℝ}
    (hR : 0 < R) (h4 : 4 * ℓ ≤ R) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0) (hκt : κ ≠ ⊤)
    (hκ : Measure.map (pbsΦ hℓ a b) (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    (γ ε : ℝ) {B : ℝ × GKEK.Phase d → GKEK.Pos d} {u : ℝ × GKEK.Phase d → ℝ}
    (h : GKEK.IsKineticCylinderUpperBoundSubsolution R hR (0, GKEK.Phase.mk a b) γ ε B u) :
    GKEK.IsKineticCylinderUpperBoundSubsolution 4 (by norm_num) (0, (0 : GKEK.Phase d)) γ ε
      (fun w => ℓ • B (pbsΦ hℓ a b w)) (fun w => u (pbsΦ hℓ a b w)) := by
  obtain ⟨hnn, G, hG, hEB, hGL, hEBV, htr⟩ := h
  have hcyl : GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d)) ⊆
      pbsΦ hℓ a b ⁻¹' GKEK.kineticCylinder R hR (0, GKEK.Phase.mk a b) :=
    fun w hw => pbsMem_cyl hℓ a b hR h4 hw
  have hmono := Measure.restrict_mono hcyl (le_refl (volume : Measure (ℝ × GKEK.Phase d)))
  refine ⟨ae_restrict_of_ae_restrict_of_subset hcyl (pbsAe_comp hℓ a b hκ0 hκ hnn), ?_⟩
  refine ⟨fun w => ℓ • G (pbsΦ hℓ a b w), pbsSubsolution_transfer hℓ a b hR h4 hκ0 hκt hκ _ hG,
    ?_, ?_, ?_, ?_⟩
  · exact (pbsMemLp_comp hℓ a b hκt hκ (hEB : MemLp u ⊤ _)).mono_measure hmono
  · exact ((pbsMemLp_comp hℓ a b hκt hκ hGL).mono_measure hmono).const_smul ℓ
  · exact ((pbsMemLp_comp hℓ a b hκt hκ (hEBV : MemLp B ⊤ _)).mono_measure hmono).const_smul ℓ
  · intro C hC
    obtain ⟨GC, hGC, hGCL⟩ := htr C hC
    exact ⟨fun w => ℓ • GC (pbsΦ hℓ a b w),
      pbsSubsolution_transfer hℓ a b hR h4 hκ0 hκt hκ _ hGC,
      ((pbsMemLp_comp hℓ a b hκt hκ hGCL).mono_measure hmono).const_smul ℓ⟩

private theorem pbsGradient_bound {U : GKEK.Pos d → ℝ} (hU : LocallyLipschitz U)
    (q₀ : GKEK.Pos d) (ρ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : GKEK.Pos d, ‖q - q₀‖ ≤ ρ → ‖gradient U q‖ ≤ K := by
  obtain ⟨K, hK⟩ := (hU.locallyLipschitzOn (s := Metric.closedBall q₀ (ρ + 1))
    ).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  refine ⟨K, K.coe_nonneg, fun q hq => ?_⟩
  have hball : Metric.ball q 1 ∈ 𝓝 q := Metric.ball_mem_nhds _ one_pos
  have hsub : Metric.ball q 1 ⊆ Metric.closedBall q₀ (ρ + 1) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc ‖y - q₀‖ = ‖(y - q) + (q - q₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - q‖ + ‖q - q₀‖ := norm_add_le _ _
      _ ≤ ρ + 1 := by linarith
  have hnorm : ‖gradient U q‖ = ‖fderiv ℝ U q‖ :=
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
  rw [hnorm]
  exact norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) hball (hK.mono hsub)

private theorem pbsMeasurableSet_cyl (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  have h1 : MeasurableSet {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 ≤ z₀.1} :=
    measurableSet_le measurable_fst measurable_const
  have h3 : MeasurableSet {z : ℝ × GKEK.Phase d |
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} :=
    measurableSet_lt (continuous_norm.comp
      ((pbsContinuous_q.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const))).measurable
      measurable_const
  have h4 : MeasurableSet {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r} :=
    measurableSet_lt (continuous_norm.comp
      (pbsContinuous_p.sub continuous_const)).measurable measurable_const
  exact h1.inter (h2.inter (h3.inter h4))

private theorem pbsDrift_bound {U : GKEK.Pos d → ℝ} {γ : ℝ} (hγ : 0 < γ) (qz pz : GKEK.Pos d)
    {K : ℝ} (hK : ∀ q : GKEK.Pos d, ‖q - qz‖ ≤ 16 * ‖pz‖ + 64 → ‖gradient U q‖ ≤ K)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {z : ℝ × GKEK.Phase d}
    (hz : z ∈ GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))) :
    ‖-ℓ • (gradient U (qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q) + γ • (pz + ℓ • z.2.p))‖ ≤
      ℓ * (K + γ * (‖pz‖ + 4)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  simp only [zero_sub, pbsZero_q, pbsZero_p, sub_zero, smul_zero] at h1 h2 h3 h4
  have hℓ2 : ℓ ^ 2 ≤ 1 := pow_le_one₀ hℓ.le hℓ1
  have hℓ3 : ℓ ^ 3 ≤ 1 := pow_le_one₀ hℓ.le hℓ1
  have hz1 : |z.1| ≤ 16 := by
    rw [abs_le]; constructor <;> nlinarith
  have hA : ‖(ℓ ^ 2 * z.1) • pz‖ ≤ 16 * ‖pz‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ℓ ^ 2)]
    have : ℓ ^ 2 * |z.1| ≤ 16 := by nlinarith [abs_nonneg z.1]
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hB : ‖ℓ ^ 3 • z.2.q‖ ≤ 64 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg z.2.q]
  have hq : ‖(qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q) - qz‖ ≤ 16 * ‖pz‖ + 64 := by
    have : (qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q) - qz =
        -((ℓ ^ 2 * z.1) • pz + ℓ ^ 3 • z.2.q) := by abel
    rw [this, norm_neg]
    exact (norm_add_le _ _).trans (by linarith)
  have hg := hK _ hq
  have hp : ‖pz + ℓ • z.2.p‖ ≤ ‖pz‖ + 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hℓ.le]
    nlinarith [norm_nonneg z.2.p]
  rw [norm_smul, norm_neg, Real.norm_of_nonneg hℓ.le]
  refine mul_le_mul_of_nonneg_left ?_ hℓ.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hγ.le]
  nlinarith

end Geometry

set_option linter.unusedVariables false in
/-- Equation (ca:eq:pde-boundary-scaling) (Step 2: kinetic scaling). For the artificial-time lifts
`f_k(t, y, p) = u_k(-y, p)` of the finite-rate errors, which are zero-source kinetic subsolutions
with drift `-∇U(-y) - γ p` on the cylinder `Q_R` centred at `(0, -q_z, p_z)`, the boundary-centered
scaling `t = ℓ²τ`, `y = -q_z + ℓ²τ p_z + ℓ³ξ`, `p = p_z + ℓη` gives, for every `ℓ < ℓ₀`, again a
zero-source kinetic subsolution on the fixed cylinder `Q₄` around `0` with the same diffusion `γε`,
and with drift bounded almost everywhere by `ℓ B_z`, where `B_z` and `ℓ₀` depend only on `z`, `γ`,
`U`, `R` and not on the rate index `j`. -/
theorem pdeBoundaryScaling {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (qa qb qi : GKEK.Pos d) (lam θA θB rA rB θ r : ℝ)
    (hθA : 0 < θA) (hθB : 0 < θB) (hrA : 0 < rA) (hrB : 0 < rB) (hθ : 0 < θ) (hr : 0 < r)
    (A B D : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAshape : A = GKEK.tiltedEllipsoid qa θA rA)
    (hBshape : B = GKEK.tiltedEllipsoid qb θB rB) (hqab : qa ≠ qb) (hAB : Disjoint A B)
    (hD : D = A ∨ D = B) (hDshape : D = GKEK.tiltedEllipsoid qi θ r) (z : GKEK.Phase d)
    (hz : z ∈ frontier D) (qz pz : GKEK.Pos d) (hqz : qz = z.q) (hpz : pz = z.p) (R : ℝ)
    (hR : 0 < R) (uFamily : {r : ℝ // 0 < r} → GKEK.Phase d → ℝ)
    (hsub : ∀ j, GKEK.IsKineticCylinderUpperBoundSubsolution R hR
      (0, GKEK.Phase.mk (-qz) pz) γ ε
      (fun w => -gradient U (-GKEK.Phase.q w.2) - γ • GKEK.Phase.p w.2)
      (fun w => uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p))) :
    ∃ Bz ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧ 4 * ℓ₀ ≤ R ∧ 0 ≤ Bz ∧ ℓ₀ * Bz ≤ 1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ₀ → ∀ j,
        GKEK.IsKineticCylinderUpperBoundSubsolution 4 (by norm_num) (0, (0 : GKEK.Phase d)) γ ε
          (fun z => -ℓ • (gradient U (qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q) +
            γ • (pz + ℓ • z.2.p)))
          (fun z => uFamily j (GKEK.Phase.mk (qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q)
            (pz + ℓ • z.2.p))) ∧
        ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))),
          ‖-ℓ • (gradient U (qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q) +
            γ • (pz + ℓ • z.2.p))‖ ≤ ℓ * Bz := by
  obtain ⟨K, hK0, hK⟩ := pbsGradient_bound hUlip qz (16 * ‖pz‖ + 64)
  set Bz : ℝ := K + γ * (‖pz‖ + 4) with hBz
  have hBz0 : 0 ≤ Bz := by positivity
  set ℓ₀ : ℝ := min (min 1 (R / 4)) (1 / (Bz + 1)) with hℓ₀
  have hℓ₀pos : 0 < ℓ₀ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hℓ₀1 : ℓ₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hℓ₀R : ℓ₀ ≤ R / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hℓ₀B : ℓ₀ ≤ 1 / (Bz + 1) := min_le_right _ _
  refine ⟨Bz, ℓ₀, hℓ₀pos, hℓ₀1, by linarith, hBz0, ?_, ?_⟩
  · have h2 : 1 / (Bz + 1) * Bz ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_right hℓ₀B hBz0).trans h2
  · intro ℓ hℓ hℓlt j
    have hℓ1 : ℓ ≤ 1 := hℓlt.le.trans hℓ₀1
    have h4 : 4 * ℓ ≤ R := by linarith [hℓlt.le.trans hℓ₀R]
    obtain ⟨κ, hκ0, hκt, hκ⟩ := pbsΦ_map_volume hℓ (-qz) pz
    have hcls := pbsClass_transfer hℓ (-qz) pz hR h4 hκ0 hκt hκ γ ε (hsub j)
    have hB : (fun z : ℝ × GKEK.Phase d =>
        -ℓ • (gradient U (qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q) + γ • (pz + ℓ • z.2.p))) =
        fun w => ℓ • (-gradient U (-(pbsΦ hℓ (-qz) pz w).2.q) - γ • (pbsΦ hℓ (-qz) pz w).2.p) := by
      funext z
      rw [pbsΦ_apply]
      simp only [pbsMk_q, pbsMk_p]
      have : -(-qz + (ℓ ^ 2 * z.1) • pz + ℓ ^ 3 • z.2.q) =
          qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q := by abel
      rw [this]
      module
    have hf : (fun z : ℝ × GKEK.Phase d => uFamily j (GKEK.Phase.mk
        (qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q) (pz + ℓ • z.2.p))) =
        fun w => uFamily j (GKEK.Phase.mk (-(pbsΦ hℓ (-qz) pz w).2.q)
          (pbsΦ hℓ (-qz) pz w).2.p) := by
      funext z
      rw [pbsΦ_apply]
      simp only [pbsMk_q, pbsMk_p]
      have : -(-qz + (ℓ ^ 2 * z.1) • pz + ℓ ^ 3 • z.2.q) =
          qz - (ℓ ^ 2 * z.1) • pz - ℓ ^ 3 • z.2.q := by abel
      rw [this]
    refine ⟨?_, ?_⟩
    · rw [hB, hf]
      exact hcls
    · exact ae_restrict_of_forall_mem (pbsMeasurableSet_cyl 4 _ _)
        (fun z hz => pbsDrift_bound hγ qz pz hK hℓ hℓ1 hz)

end GKEK.Internal.Capacity

end
