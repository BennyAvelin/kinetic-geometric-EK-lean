/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqLoc
public import GeometricKineticEK.Helper.Regularity.KrPropEE
public import GeometricKineticEK.Helper.Regularity.KrEqFBounds.ThreeTermNorm
public import GeometricKineticEK.Helper.Regularity.KrEqFBounds.RadiusAlgebra
public import GeometricKineticEK.Helper.Regularity.KrEqFBounds.SupportL1

/-! # Past-time forcing bounds -/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped ContDiff ENNReal Topology Laplacian

namespace GKEK.Internal.Regularity

private def fBoundsPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem fBoundsPhasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    fBoundsPhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private theorem fBoundsPhaseMkAdd {d : ℕ} (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem fBoundsPhaseMkZero {d : ℕ} :
    (GKEK.Phase.mk (0 : GKEK.Pos d) 0 : GKEK.Phase d) = 0 := by
  apply WithLp.ofLp_injective
  rfl

private theorem fBoundsPhaseMkQP {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private def fBoundsPhaseIntoSpaceTime {d : ℕ}
    (A : GKEK.Pos d →L[ℝ] GKEK.Phase d) :
    GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod A

private theorem fBoundsFDerivAffineCompApply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun y => g (L y + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => g (L y + a)) = g ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem fBoundsPSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) p e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    fBoundsPhasePairLinear 0 (ContinuousLinearMap.id ℝ (GKEK.Pos d))
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := fBoundsPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk q 0)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk q x) := by
    apply Prod.ext
    · simp [L, fBoundsPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk q 0 = GKEK.Phase.mk q x
      rw [fBoundsPhasePairLinear_apply, ← fBoundsPhaseMkAdd]
      simp
  have hpoint : L p + a = (t, GKEK.Phase.mk q p) := hmap p
  have hcomp := fBoundsFDerivAffineCompApply g L a p e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := by rfl
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
      congr 2

private theorem fBoundsTimeFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hcomp := fBoundsFDerivAffineCompApply φ L a z.1 1
    (by simpa [hpoint] using hφ.contDiffAt.differentiableAt (by norm_num))
  have hline : (fun t : ℝ => φ (t, z.2)) = fun t => φ (L t + a) := by
    funext t
    simp [L, a]
  rw [GKEK.dT, hline]
  change deriv (fun t : ℝ => φ (L t + a)) z.1 = _
  calc
    deriv (fun t : ℝ => φ (L t + a)) z.1 =
        fderiv ℝ (fun t : ℝ => φ (L t + a)) z.1 1 :=
      (fderiv_apply_one_eq_deriv
        (f := fun t : ℝ => φ (L t + a)) (x := z.1)).symm
    _ = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
      simpa [L, a, fBoundsPhaseMkZero] using hcomp

private theorem fBoundsGradientCoordinate {d : ℕ} (g : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  calc
    gradient g x i = inner ℝ (gradient g x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ g x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem fBoundsDerivativesZeroOutsideSupport {d : ℕ}
    (χ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport χ) :
    GKEK.gradP χ z = 0 ∧ GKEK.gradQ χ z = 0 ∧ GKEK.dT χ z = 0 := by
  have hfd : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have hdiff : DifferentiableAt ℝ χ z := hχ.differentiable (by norm_num) z
  have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl (fBoundsPhaseMkQP z.2)
  have hp : GKEK.gradP χ z = 0 := by
    ext i
    change gradient (fun p : GKEK.Pos d => χ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = 0
    rw [fBoundsGradientCoordinate, fBoundsPSliceFDeriv χ z.1 z.2.q z.2.p
      (EuclideanSpace.single i 1) hdiff, hpoint, hfd]
    simp
  have hq : GKEK.gradQ χ z = 0 := by
    ext i
    change gradient (fun q : GKEK.Pos d => χ (z.1, GKEK.Phase.mk q z.2.p))
      z.2.q i = 0
    rw [fBoundsGradientCoordinate]
    -- The position-slice derivative is obtained from the same affine composition.
    let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
      fBoundsPhasePairLinear (ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0
    let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := fBoundsPhaseIntoSpaceTime A
    let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk 0 z.2.p)
    have hmap (x : GKEK.Pos d) : L x + a =
        (z.1, GKEK.Phase.mk x z.2.p) := by
      apply Prod.ext
      · simp [L, fBoundsPhaseIntoSpaceTime, a]
      · change A x + GKEK.Phase.mk 0 z.2.p = GKEK.Phase.mk x z.2.p
        rw [fBoundsPhasePairLinear_apply, ← fBoundsPhaseMkAdd]
        simp
    have hpoint' : L z.2.q + a = z := by
      rw [hmap, fBoundsPhaseMkQP]
    have hcomp := fBoundsFDerivAffineCompApply χ L a z.2.q
      (EuclideanSpace.single i 1) (by simpa [hpoint'] using hdiff)
    have hfun : (fun q : GKEK.Pos d => χ (z.1, GKEK.Phase.mk q z.2.p)) =
        fun q => χ (L q + a) := by
      funext q
      rw [hmap]
    rw [hfun, hcomp, hpoint', hfd]
    simp
  have ht : GKEK.dT χ z = 0 := by
    rw [fBoundsTimeFDeriv χ hχ z, hfd]
    simp
  exact ⟨hp, hq, ht⟩

private theorem fBoundsCutoffDerivativesMeasurable {d : ℕ}
    (χ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    Measurable (GKEK.gradP χ) ∧ Measurable (GKEK.gradQ χ) ∧
      Measurable (GKEK.dT χ) := by
  have hχdiff (z : ℝ × GKEK.Phase d) : DifferentiableAt ℝ χ z :=
    hχ.differentiable (by norm_num) z
  have hfd : Continuous (fun z : ℝ × GKEK.Phase d => fderiv ℝ χ z) :=
    hχ.continuous_fderiv (by simp)
  have hPpi : Continuous (fun z : ℝ × GKEK.Phase d =>
      WithLp.ofLp (GKEK.gradP χ z)) := by
    apply continuous_pi
    intro i
    have hcoord : (fun z : ℝ × GKEK.Phase d =>
        (WithLp.ofLp (GKEK.gradP χ z)) i) =
          fun z => fderiv ℝ χ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      funext z
      change gradient (fun p : GKEK.Pos d => χ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p i = _
      rw [fBoundsGradientCoordinate,
        fBoundsPSliceFDeriv χ z.1 z.2.q z.2.p (EuclideanSpace.single i 1)
          (hχdiff z)]
      rfl
    rw [hcoord]
    exact (hfd.clm_apply continuous_const)
  have hQpi : Continuous (fun z : ℝ × GKEK.Phase d =>
      WithLp.ofLp (GKEK.gradQ χ z)) := by
    apply continuous_pi
    intro i
    have hcoord : (fun z : ℝ × GKEK.Phase d =>
        (WithLp.ofLp (GKEK.gradQ χ z)) i) =
          fun z => fderiv ℝ χ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
      funext z
      change gradient (fun q : GKEK.Pos d => χ (z.1, GKEK.Phase.mk q z.2.p))
        z.2.q i = _
      rw [fBoundsGradientCoordinate]
      let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
        fBoundsPhasePairLinear (ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0
      let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := fBoundsPhaseIntoSpaceTime A
      let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk 0 z.2.p)
      have hmap (x : GKEK.Pos d) : L x + a = (z.1, GKEK.Phase.mk x z.2.p) := by
        apply Prod.ext
        · simp [L, fBoundsPhaseIntoSpaceTime, a]
        · change A x + GKEK.Phase.mk 0 z.2.p = GKEK.Phase.mk x z.2.p
          rw [fBoundsPhasePairLinear_apply, ← fBoundsPhaseMkAdd]
          simp
      have hpoint : L z.2.q + a = z := by rw [hmap, fBoundsPhaseMkQP]
      have hcomp := fBoundsFDerivAffineCompApply χ L a z.2.q
        (EuclideanSpace.single i 1) (by simpa [hpoint] using hχdiff z)
      have hfun : (fun q : GKEK.Pos d => χ (z.1, GKEK.Phase.mk q z.2.p)) =
          fun q => χ (L q + a) := by
        funext q
        rw [hmap]
      rw [hfun, hcomp, hpoint]
      rfl
    rw [hcoord]
    exact (hfd.clm_apply continuous_const)
  have hPcont : Continuous (GKEK.gradP χ) := by
    convert (PiLp.continuous_toLp (p := 2)
      (β := fun _ : Fin d => ℝ)).comp hPpi using 1
    ext z
    rfl
  have hQcont : Continuous (GKEK.gradQ χ) := by
    convert (PiLp.continuous_toLp (p := 2)
      (β := fun _ : Fin d => ℝ)).comp hQpi using 1
    ext z
    rfl
  constructor
  · exact hPcont.measurable
  constructor
  · exact hQcont.measurable
  · have heq : GKEK.dT χ = fun z => fderiv ℝ χ z (1, GKEK.Phase.mk 0 0) := by
      funext z
      exact fBoundsTimeFDeriv χ hχ z
    rw [heq]
    exact (hfd.clm_apply continuous_const).measurable

/-- The localized forcing bounds. For the intermediate radius in the energy estimate, the cutoff
loss is at most sixteen times the outer loss. -/
theorem localizedForcingBoundsEnergyFactor {r R u : ℝ}
    (hr : 0 < r) (hrR : r < R) (hu : u = (r + 3 * R) / 4) :
    1 + (R - u)⁻¹ ^ 2 + R / ((R - u) * u ^ 2) + 1 / ((R - u) * u) ≤
      16 * (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) + 1 / ((R - r) * r)) := by
  have hgap : 0 < R - r := sub_pos.mpr hrR
  have hRpos : 0 < R := lt_trans hr hrR
  have huR : 0 < u := by rw [hu]; linarith only [hr, hRpos]
  have hgapEq : R - u = (R - r) / 4 := by rw [hu]; ring
  have hinv : (R - u)⁻¹ = 4 * (R - r)⁻¹ := by
    rw [hgapEq]
    field_simp
  have hru : r ≤ u := by rw [hu]; linarith
  have hinvu : 0 ≤ u⁻¹ := inv_nonneg.mpr huR.le
  have hinvr : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hinvu_le : u⁻¹ ≤ r⁻¹ := by
    simpa [one_div] using (one_div_le_one_div_of_le hr hru)
  have hinvu_sq : u⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := pow_le_pow_left₀ hinvu hinvu_le 2
  have hterm2 : R / ((R - u) * u ^ 2) =
      4 * R * (R - r)⁻¹ * u⁻¹ ^ 2 := by
    rw [hgapEq]
    field_simp
  have hterm3 : 1 / ((R - u) * u) =
      4 * (R - r)⁻¹ * u⁻¹ := by
    rw [hgapEq]
    field_simp
  rw [hinv, hterm2, hterm3]
  calc
    1 + (4 * (R - r)⁻¹) ^ 2 + 4 * R * (R - r)⁻¹ * u⁻¹ ^ 2 +
        4 * (R - r)⁻¹ * u⁻¹ ≤
      1 + 16 * (R - r)⁻¹ ^ 2 + 4 * R * (R - r)⁻¹ * r⁻¹ ^ 2 +
        4 * (R - r)⁻¹ * r⁻¹ := by
          have hcoef₂ : 0 ≤ 4 * R * (R - r)⁻¹ := by positivity
          have hcoef₃ : 0 ≤ 4 * (R - r)⁻¹ := by positivity
          have hmul₂ := mul_le_mul_of_nonneg_left hinvu_sq hcoef₂
          have hmul₃ := mul_le_mul_of_nonneg_left hinvu_le hcoef₃
          have hring : (4 * (R - r)⁻¹) ^ 2 =
              16 * (R - r)⁻¹ ^ 2 := by ring
          linarith only [hmul₂, hmul₃, hring]
    _ ≤ 16 * (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
        1 / ((R - r) * r)) := by
          have hg0 : 0 ≤ (R - r)⁻¹ := inv_nonneg.mpr hgap.le
          have hr0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
          field_simp
          nlinarith [mul_nonneg hg0 (sq_nonneg r⁻¹),
            mul_nonneg hg0 (sq_nonneg r⁻¹)]

private theorem fBoundsCoefficientOpNorm {d : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (T : GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (hsym : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hquad : ∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ (T x) x ∧
      inner ℝ (T x) x ≤ Λ * ‖x‖ ^ 2) :
    ‖T‖ ≤ Λ := by
  have hSym : (T : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d).IsSymmetric := hsym
  rw [T.norm_eq_iSup_rayleighQuotient hSym]
  change (⨆ x : GKEK.Pos d, |T.rayleighQuotient x|) ≤ Λ
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hΛ
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hq : T.rayleighQuotient x = inner ℝ (T x) x / ‖x‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [hq]
  apply abs_le.mpr
  constructor
  · have hnonneg : 0 ≤ inner ℝ (T x) x / ‖x‖ ^ 2 :=
      div_nonneg (by nlinarith [(hquad x).1]) (le_of_lt hxnorm)
    nlinarith [hnonneg]
  · exact (div_le_iff₀ hxnorm).2 (hquad x).2

private theorem fBoundsCylinderMeasurable {d : ℕ} (R : ℝ) (hR : 0 < R)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder R hR z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private def fBoundsPhaseBox {d : ℕ} (s : ℝ) : Set (GKEK.Phase d) :=
  {x | ‖x.q‖ ≤ s ^ 3 ∧ ‖x.p‖ ≤ s}

private def fBoundsSupportBox {d : ℕ} (s : ℝ) : Set (ℝ × GKEK.Phase d) :=
  Set.Icc (-s ^ 2) 0 ×ˢ fBoundsPhaseBox s

private def fBoundsMarginBox {d : ℕ} (s : ℝ) : Set (ℝ × GKEK.Phase d) :=
  {z | -s ^ 2 ≤ z.1 ∧ ‖z.2.q‖ ≤ s ^ 3 ∧ ‖z.2.p‖ ≤ s}

private theorem fBoundsPhaseBoxClosed {d : ℕ} (s : ℝ) :
    IsClosed (fBoundsPhaseBox (d := d) s) := by
  change IsClosed ({x : GKEK.Phase d | ‖x.q‖ ≤ s ^ 3} ∩
    {x : GKEK.Phase d | ‖x.p‖ ≤ s})
  have hq : Continuous (fun x : GKEK.Phase d => ‖x.q‖) := by
    fun_prop [GKEK.Phase.q]
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
    fun_prop [GKEK.Phase.p]
  exact (isClosed_le hq continuous_const).inter (isClosed_le hp continuous_const)

private theorem fBoundsMarginBoxClosed {d : ℕ} (s : ℝ) :
    IsClosed (fBoundsMarginBox (d := d) s) := by
  change IsClosed ({z : ℝ × GKEK.Phase d | -s ^ 2 ≤ z.1} ∩
    {z | ‖z.2.q‖ ≤ s ^ 3 ∧ ‖z.2.p‖ ≤ s})
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    fun_prop [GKEK.Phase.q]
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    fun_prop [GKEK.Phase.p]
  rw [show {z : ℝ × GKEK.Phase d | ‖z.2.q‖ ≤ s ^ 3 ∧ ‖z.2.p‖ ≤ s} =
      {z | ‖z.2.q‖ ≤ s ^ 3} ∩ {z | ‖z.2.p‖ ≤ s} by ext; simp]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le hq continuous_const).inter (isClosed_le hp continuous_const))

private theorem fBoundsOpenCenteredCylinder {d : ℕ} (R : ℝ) (hR : 0 < R) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) R hR
      (0, GKEK.Phase.mk (d := d) 0 0)) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    fun_prop [GKEK.Phase.q]
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    fun_prop [GKEK.Phase.p]
  have hOpen : IsOpen {z : ℝ × GKEK.Phase d |
      -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hOpen

private theorem fBoundsPhaseBoxMeasurable {d : ℕ} (s : ℝ) :
    MeasurableSet (fBoundsPhaseBox (d := d) s) := by
  change MeasurableSet {x : GKEK.Phase d | ‖x.q‖ ≤ s ^ 3 ∧ ‖x.p‖ ≤ s}
  rw [show {x : GKEK.Phase d | ‖x.q‖ ≤ s ^ 3 ∧ ‖x.p‖ ≤ s} =
      {x | ‖x.q‖ ≤ s ^ 3} ∩ {x | ‖x.p‖ ≤ s} by ext; simp]
  exact (measurableSet_le (by fun_prop [GKEK.Phase.q]) measurable_const).inter
    (measurableSet_le (by fun_prop [GKEK.Phase.p]) measurable_const)

private theorem fBoundsSupportBoxMeasurable {d : ℕ} (s : ℝ) :
    MeasurableSet (fBoundsSupportBox (d := d) s) := by
  exact measurableSet_Icc.prod (fBoundsPhaseBoxMeasurable (d := d) s)

private theorem fBoundsSupportBoxClosed {d : ℕ} (s : ℝ) :
    IsClosed (fBoundsSupportBox (d := d) s) := by
  exact isClosed_Icc.prod (fBoundsPhaseBoxClosed (d := d) s)

private theorem fBoundsSupportBoxSubsetCylinder {d : ℕ} {s R : ℝ}
    (hs : 0 < s) (hsR : s < R) :
    fBoundsSupportBox (d := d) s ⊆
      GKEK.kineticCylinder R (lt_trans hs hsR) (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  change z ∈ Set.Icc (-s ^ 2) 0 ×ˢ
    {x : GKEK.Phase d | ‖x.q‖ ≤ s ^ 3 ∧ ‖x.p‖ ≤ s} at hz
  rcases hz with ⟨⟨ht, ht0⟩, hphase⟩
  rcases hphase with ⟨hq, hp⟩
  have hRpos : 0 < R := lt_trans hs hsR
  have hsum : 0 < R + s := by linarith
  have hs2 : s ^ 2 < R ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hsR) hsum]
  have hs3 : s ^ 3 < R ^ 3 := by
    have hfactor : 0 < R ^ 2 + R * s + s ^ 2 := by positivity
    nlinarith [mul_pos (sub_pos.mpr hsR) hfactor]
  have hresult : -R ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R :=
    ⟨by nlinarith [ht], ht0, hq.trans_lt hs3, hp.trans_lt hsR⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hresult

private theorem fBoundsCenteredCylinderSubset {d : ℕ} {s R : ℝ}
    (hs : 0 < s) (hsR : s < R) :
    GKEK.kineticCylinder s hs (0, GKEK.Phase.mk (d := d) 0 0) ⊆
      GKEK.kineticCylinder R (lt_trans hs hsR) (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hRpos : 0 < R := lt_trans hs hsR
  have hs2 : s ^ 2 < R ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hsR) (by linarith : 0 < R + s)]
  have hs3 : s ^ 3 < R ^ 3 := by
    have hfactor : 0 < R ^ 2 + R * s + s ^ 2 := by positivity
    nlinarith [mul_pos (sub_pos.mpr hsR) hfactor]
  have hz' : -s ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz
  rcases hz' with ⟨ht, ht0, hq, hp⟩
  have hresult : -R ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R :=
    ⟨by nlinarith [ht], ht0, lt_trans hq hs3, lt_trans hp hsR⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hresult

private theorem fBoundsEuclideanBallVolumeBound {d : ℕ} {r : ℝ} :
    volume (Metric.closedBall (0 : GKEK.Pos d) r) ≤ ENNReal.ofReal (2 * r) ^ d := by
  let cube : Set (Fin d → ℝ) := Set.Icc (fun _ => -r) (fun _ => r)
  have hcubeMeas : MeasurableSet cube := by
    dsimp [cube]
    exact measurableSet_Icc
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → GKEK.Pos d) ⁻¹'
      Metric.closedBall 0 r ⊆ cube := by
    intro x hx
    change x ∈ Set.Icc (fun _ => -r) (fun _ => r)
    rw [Set.mem_Icc]
    constructor
    · intro i
      have hnorm : ‖WithLp.toLp 2 x‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hcoord : |x i| ≤ r := by
        calc
          |x i| = ‖(WithLp.toLp 2 x : GKEK.Pos d) i‖ := by simp
          _ ≤ ‖WithLp.toLp 2 x‖ := by
            exact PiLp.norm_apply_le (WithLp.toLp 2 x) i
          _ ≤ r := hnorm
      exact (abs_le.mp hcoord).1
    · intro i
      have hnorm : ‖WithLp.toLp 2 x‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hcoord : |x i| ≤ r := by
        calc
          |x i| = ‖(WithLp.toLp 2 x : GKEK.Pos d) i‖ := by simp
          _ ≤ ‖WithLp.toLp 2 x‖ := by
            exact PiLp.norm_apply_le (WithLp.toLp 2 x) i
          _ ≤ r := hnorm
      exact (abs_le.mp hcoord).2
  have hpreMeasure :
      volume ((WithLp.toLp 2 : (Fin d → ℝ) → GKEK.Pos d) ⁻¹'
        Metric.closedBall (0 : GKEK.Pos d) r) =
        volume (Metric.closedBall (0 : GKEK.Pos d) r) :=
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (s := Metric.closedBall (0 : GKEK.Pos d) r) measurableSet_closedBall.nullMeasurableSet
  calc
    volume (Metric.closedBall (0 : GKEK.Pos d) r) =
        volume ((WithLp.toLp 2 : (Fin d → ℝ) → GKEK.Pos d) ⁻¹'
          Metric.closedBall 0 r) := hpreMeasure.symm
    _ ≤ volume cube := measure_mono hpre
    _ = ENNReal.ofReal (2 * r) ^ d := by
      dsimp [cube]
      rw [Real.volume_Icc_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show r - -r = 2 * r by ring]

private theorem fBoundsPhaseBoxVolume {d : ℕ} {s : ℝ} (hs : 0 < s) :
    volume (fBoundsPhaseBox (d := d) s) ≤
      ENNReal.ofReal (2 ^ (2 * d) * s ^ (4 * d)) := by
  let T : Set (GKEK.Pos d × GKEK.Pos d) :=
    Metric.closedBall 0 (s ^ 3) ×ˢ Metric.closedBall 0 s
  have hTmeas : MeasurableSet T :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hpre : (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) ⁻¹' T =
      fBoundsPhaseBox (d := d) s := by
    ext x
    simp [T, fBoundsPhaseBox, GKEK.Phase.q, GKEK.Phase.p,
      Metric.mem_closedBall, dist_eq_norm]
  have hMP : MeasurePreserving
      (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) volume volume :=
    WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hq := fBoundsEuclideanBallVolumeBound (d := d) (r := s ^ 3)
  have hp := fBoundsEuclideanBallVolumeBound (d := d) (r := s)
  calc
    volume (fBoundsPhaseBox (d := d) s) = volume ((WithLp.ofLp :
        GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) ⁻¹' T) := by rw [hpre]
    _ = volume T := hMP.measure_preimage hTmeas.nullMeasurableSet
    _ = volume (Metric.closedBall (0 : GKEK.Pos d) (s ^ 3)) *
        volume (Metric.closedBall (0 : GKEK.Pos d) s) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ ≤ ENNReal.ofReal (2 * (s ^ 3)) ^ d * ENNReal.ofReal (2 * s) ^ d :=
      mul_le_mul hq hp (by positivity) (by positivity)
    _ = ENNReal.ofReal (2 ^ (2 * d) * s ^ (4 * d)) := by
      rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * s ^ 3) d,
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * s) d]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * s ^ 3) ^ d)]
      congr 1
      calc
        (2 * s ^ 3) ^ d * (2 * s) ^ d = ((2 * s ^ 3) * (2 * s)) ^ d :=
          (mul_pow _ _ _).symm
        _ = (2 ^ 2 * s ^ 4) ^ d := by
          congr 1
          ring
        _ = 2 ^ (2 * d) * s ^ (4 * d) := by rw [mul_pow, ← pow_mul, ← pow_mul]

private theorem fBoundsSupportBoxVolume {d : ℕ} {s : ℝ} (hs : 0 < s) :
    volume (fBoundsSupportBox (d := d) s) ≤
      ENNReal.ofReal (2 ^ (2 * d) * s ^ (4 * d + 2)) := by
  rw [fBoundsSupportBox, Measure.volume_eq_prod, Measure.prod_prod]
  rw [show volume (Set.Icc (-s ^ 2) (0 : ℝ)) = ENNReal.ofReal (s ^ 2) by
    rw [Real.volume_Icc]
    congr 1
    ring]
  calc
    ENNReal.ofReal (s ^ 2) * volume (fBoundsPhaseBox (d := d) s) ≤
        ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (2 ^ (2 * d) * s ^ (4 * d)) :=
      by gcongr; exact fBoundsPhaseBoxVolume hs
    _ = ENNReal.ofReal (2 ^ (2 * d) * s ^ (4 * d + 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ s ^ 2)]
      congr 1
      rw [pow_add]
      ring

private theorem fBoundsL2NormAsIntegral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (f : α → E)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal := by
  rw [toReal_eLpNorm]
  symm
  simpa using lpNorm_eq_integral_norm_rpow_toReal (f := f) (p := (2 : ℝ≥0∞))
    (by norm_num) (by norm_num) hf.aestronglyMeasurable

private theorem fBoundsRealL2IntegralEq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : MemLp f (2 : ℝ≥0∞) μ) :
    ∫ x, f x ^ 2 ∂μ = (eLpNorm f (2 : ℝ≥0∞) μ).toReal ^ 2 := by
  have hnorm := fBoundsL2NormAsIntegral f hf
  have hroot : Real.sqrt (∫ x, f x ^ 2 ∂μ) =
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal := by
    simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using hnorm
  have hnonneg : 0 ≤ ∫ x, f x ^ 2 ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
  calc
    ∫ x, f x ^ 2 ∂μ = Real.sqrt (∫ x, f x ^ 2 ∂μ) ^ 2 := by
      rw [Real.sq_sqrt hnonneg]
    _ = (eLpNorm f (2 : ℝ≥0∞) μ).toReal ^ 2 := by rw [hroot]

private theorem fBoundsIntegralProduct {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ∫ x, |f x| * |g x| ∂μ ≤
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
  have h := integral_mul_norm_le_Lp_mul_Lq
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have hnorm (u : α → ℝ) (hu : MemLp u (2 : ℝ≥0∞) μ) :
      (∫ x, ‖u x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        (eLpNorm u (2 : ℝ≥0∞) μ).toReal :=
    fBoundsL2NormAsIntegral u hu
  calc
    ∫ x, |f x| * |g x| ∂μ ≤
        (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      simpa [Real.norm_eq_abs] using h
    _ = (eLpNorm f (2 : ℝ≥0∞) μ).toReal *
        (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
      rw [hnorm f hf, hnorm g hg]

private theorem fBoundsAbsFourSum (a b c e : ℝ) :
    |a + b + c + e| ≤ |a| + |b| + |c| + |e| := by
  calc
    |a + b + c + e| ≤ |a + b + c| + |e| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |e| := by
      have h := abs_add_le (a + b) c
      nlinarith
    _ ≤ |a| + |b| + |c| + |e| := by
      have h := abs_add_le a b
      nlinarith

set_option linter.style.haveILetI false in
private theorem fBoundsLocallyIntegrableCoordinate {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) (i : Fin d) :
    LocallyIntegrableOn (fun z => g z i) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hmem := hg K hK hKU
  have hfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI fBoundsFiniteK : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hfinite⟩
  have hcoord : MemLp (fun z => g z i) 2 (volume.restrict K) := by
    change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (g z))
      2 (volume.restrict K)
    exact hmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hcoord.integrable (by norm_num)

private theorem fBoundsWeakGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₁)
    (h₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  classical
  have hcoord (g : ℝ × GKEK.Phase d → GKEK.Pos d)
      (hg : GKEK.HasWeakMomentumGradientSpacetimeOn U f g) (i : Fin d) :
      LocallyIntegrableOn (fun z => g z i) U volume :=
    fBoundsLocallyIntegrableCoordinate hU g hg.2.2.2.1 i
  have hzero (i : Fin d) : ∀ᵐ z ∂volume, z ∈ U → g₁ z i - g₂ z i = 0 := by
    have hloc : LocallyIntegrableOn (fun z => g₁ z i - g₂ z i) U volume :=
      (hcoord g₁ h₁ i).sub (hcoord g₂ h₂ i)
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφsmooth hφcompact hφsupport
    have hφzero : ∀ z, z ∉ tsupport φ → φ z = 0 := by
      intro z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hprodInt (g : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hg : LocallyIntegrableOn (fun z => g z i) U volume) :
        Integrable (fun z => g z i * φ z) volume := by
      have hlocprod : LocallyIntegrableOn (fun z => g z i * φ z) U volume :=
        hg.mul_continuousOn hφsmooth.continuous.continuousOn hU.isLocallyClosed
      have hprodK : IntegrableOn (fun z => g z i * φ z) (tsupport φ) volume :=
        hlocprod.integrableOn_compact_subset hφsupport hφcompact
      have hsupp : Function.support (fun z => g z i * φ z) ⊆ tsupport φ := by
        intro z hz
        apply subset_tsupport φ
        apply Function.mem_support.mpr
        intro hzero
        apply hz
        simp [hzero]
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
    have hprod₁ := hprodInt g₁ (hcoord g₁ h₁ i)
    have hprod₂ := hprodInt g₂ (hcoord g₂ h₂ i)
    have htest : GKEK.IsSmoothCompactTimePhaseTest φ := ⟨hφsmooth, hφcompact⟩
    have heq₁ := h₁.2.2.2.2 φ htest hφsupport i
    have heq₂ := h₂.2.2.2.2 φ htest hφsupport i
    have hsetEq : (∫ z in U, g₁ z i * φ z ∂volume) =
        ∫ z in U, g₂ z i * φ z ∂volume := by linarith
    have hwhole₁ : (∫ z in U, g₁ z i * φ z ∂volume) =
        ∫ z, g₁ z i * φ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hφzero z (fun hs => hz (hφsupport hs))]
    have hwhole₂ : (∫ z in U, g₂ z i * φ z ∂volume) =
        ∫ z, g₂ z i * φ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hφzero z (fun hs => hz (hφsupport hs))]
    have hwholeEq : (∫ z, g₁ z i * φ z ∂volume) =
        ∫ z, g₂ z i * φ z ∂volume := by
      calc
        _ = ∫ z in U, g₁ z i * φ z ∂volume := hwhole₁.symm
        _ = ∫ z in U, g₂ z i * φ z ∂volume := hsetEq
        _ = ∫ z, g₂ z i * φ z ∂volume := hwhole₂
    have hφInt₁ : Integrable (fun z => φ z * g₁ z i) volume := by
      simpa [mul_comm] using hprod₁
    have hφInt₂ : Integrable (fun z => φ z * g₂ z i) volume := by
      simpa [mul_comm] using hprod₂
    change ∫ z, φ z * (g₁ z i - g₂ z i) ∂volume = 0
    rw [show (fun z => φ z * (g₁ z i - g₂ z i)) =
      (fun z => φ z * g₁ z i - φ z * g₂ z i) by funext z; ring]
    rw [integral_sub hφInt₁ hφInt₂]
    simpa [mul_comm] using (sub_eq_zero.mpr hwholeEq)
  have hcoordAE : ∀ i : Fin d, ∀ᵐ z ∂volume, z ∈ U → g₁ z i = g₂ z i := by
    intro i
    filter_upwards [hzero i] with z hz hzU
    exact sub_eq_zero.mp (hz hzU)
  have hall : ∀ᵐ z ∂volume, ∀ i : Fin d, z ∈ U → g₁ z i = g₂ z i :=
    ae_all_iff.2 hcoordAE
  have hvector : ∀ᵐ z ∂volume, z ∈ U → g₁ z = g₂ z := by
    filter_upwards [hall] with z hz hzU
    ext i
    exact hz i hzU
  exact (ae_restrict_iff' hU.measurableSet).2 hvector

set_option maxHeartbeats 600000 in
-- The fixed nested target's energy, support, and two norm estimates elaborate together above
-- the default budget; the three localized majorant steps are factored into lemmas.
set_option linter.style.haveILetI false in
set_option linter.style.longLine false in
/-- The localized forcing bounds. -/
theorem localizedForcingBounds {d : ℕ} : ∃ Cvol : ℝ, 0 < Cvol ∧ ∀ (lam Λ : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ Cχ : ℝ, 0 < Cχ → ∀ R r : ℝ, (hR : 0 < R) → (hr : 0 < r) → (hrR : r < R) → let s : ℝ := (r + R) / 2; let U : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0); let QR : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0); ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ A B S → GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f → (hsub : GKEK.IsWeakSubsolution U A B S f) → (∀ᵐ z ∂volume.restrict QR, 0 ≤ f z) → let Gf : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hsub; ∀ χ : ℝ × GKEK.Phase d → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) → (∀ z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0), χ z = 1) → Function.support χ ⊆ {z : ℝ × GKEK.Phase d | -s ^ 2 < z.1 ∧ ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s} → (∀ z, ‖GKEK.gradP χ z‖ ≤ Cχ / (R - r)) → (∀ z, |GKEK.kineticTransport χ z| ≤ Cχ * ((R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2)) → let F₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if z.1 < 0 then χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (Gf z)) - f z • GKEK.gradP χ z else 0; let F₂ : ℝ × GKEK.Phase d → ℝ := fun z => if z.1 < 0 then -inner ℝ (A z (Gf z)) (GKEK.gradP χ z) + χ z * inner ℝ (B z) (Gf z) + χ z * S z + f z * GKEK.kineticTransport χ z else 0; let Cprime : ℝ := (1 + (R - r)⁻¹) * (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) + 1 / ((R - r) * r)); Integrable F₁ ∧ Integrable F₂ ∧ MemLp F₁ 2 volume ∧ MemLp F₂ 2 volume ∧ (eLpNorm F₁ 2 volume).toReal + (eLpNorm F₂ 2 volume).toReal ≤ C * max 1 Cχ * Cprime * ((eLpNorm f 2 (volume.restrict QR)).toReal + (eLpNorm S 2 (volume.restrict QR)).toReal) ∧ ∫ z, ‖F₁ z‖ ∂volume + ∫ z, |F₂ z| ∂volume ≤ Cvol * R ^ (2 * d + 1) * ((eLpNorm F₁ 2 volume).toReal + (eLpNorm F₂ 2 volume).toReal) := by
  classical
  refine ⟨2 ^ d, by positivity, ?_⟩
  intro lam Λ
  obtain ⟨CE, hCE, hEnergy⟩ := energyEstimate (d := d) lam Λ
  refine ⟨10000 * (1 + CE) * (1 + |Λ|) ^ 2, by positivity, ?_⟩
  intro Cχ hCχ R r hR hr hrR
  dsimp only
  intro A B S f hcoef hH hsub hnonneg χ hχsmooth hχcompact hχrange hχone
    hχsupport hχgrad hχtransport
  let s : ℝ := (r + R) / 2
  let u : ℝ := (s + R) / 2
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)
  let QR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)
  let Qs : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder s (by dsimp [s]; linarith) (0, GKEK.Phase.mk 0 0)
  let Qu : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder u (by dsimp [u, s]; linarith) (0, GKEK.Phase.mk 0 0)
  let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  have hs : 0 < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hsU : s < u := by dsimp [u]; linarith
  have huR : u < R := by dsimp [u, s]; linarith
  have hu : 0 < u := lt_trans hs hsU
  have huEq : u = (r + 3 * R) / 4 := by dsimp [u, s]; ring
  have hQR := GKEK.Internal.Regularity.centered_kinetic_cylinder_measure
    (d := d) R hR
  let Gf : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hsub
  have hsubG : GKEK.WeakSubsolutionWithGradient U A B S f Gf :=
    Classical.choose_spec hsub
  have hHorig := hH
  rcases hH with ⟨GH, hfH, hGH, hGHweak⟩
  have hGae : Gf =ᵐ[volume.restrict U] GH :=
    fBoundsWeakGradientUnique (fBoundsOpenCenteredCylinder R hR) hsubG.1 hGHweak
  have hGaeQR : Gf =ᵐ[volume.restrict QR] GH := by
    rw [← hQR.1]
    exact hGae
  have hGQR : MemLp Gf (2 : ℝ≥0∞) (volume.restrict QR) :=
    (memLp_congr_ae hGaeQR).mpr hGH
  have hSbound : GKEK.EssentiallyBoundedOn volume Set.univ S :=
    hcoef.2.2.2.2.2.2
  have hSglobal : MemLp S ∞ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hSbound
  have hSQRtop : MemLp S ∞ (volume.restrict QR) :=
    hSglobal.mono_measure Measure.restrict_le_self
  letI fBoundsQRFinite : IsFiniteMeasure (volume.restrict QR) :=
    ⟨by simpa [QR] using hQR.2⟩
  have hSQR : MemLp S 2 (volume.restrict QR) :=
    hSQRtop.mono_exponent (by norm_num)
  have hQRmeas : MeasurableSet QR := fBoundsCylinderMeasurable R hR z₀
  have hLam : 0 < lam := hcoef.1
  have hLamΛ : lam ≤ Λ := hcoef.2.1
  have hΛ : 0 ≤ Λ := le_trans hLam.le hLamΛ
  have hcoeffAE := hcoef.2.2.2.2.2.1
  have hAop : ∀ᵐ z ∂volume, ‖A z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact fBoundsCoefficientOpNorm hLam hΛ (A z) hz.1 hz.2.1
  have hBbound : ∀ᵐ z ∂volume, ‖B z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact hz.2.2
  have hAopQR : ∀ᵐ z ∂volume.restrict QR, ‖A z‖ ≤ Λ :=
    (ae_restrict_iff' hQRmeas).2 (hAop.mono fun z hz _ => hz)
  have hBboundQR : ∀ᵐ z ∂volume.restrict QR, ‖B z‖ ≤ Λ :=
    (ae_restrict_iff' hQRmeas).2 (hBbound.mono fun z hz _ => hz)
  let a : ℝ := (eLpNorm f (2 : ℝ≥0∞) (volume.restrict QR)).toReal
  let b : ℝ := (eLpNorm S (2 : ℝ≥0∞) (volume.restrict QR)).toReal
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hfSqInt : Integrable (fun z => f z ^ 2) (volume.restrict QR) := by
    change Integrable (fun z => f z ^ 2)
      (volume.restrict (GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)))
    convert hfH.integrable_mul hfH using 1
    ext z
    simp [pow_two]
  have hfSInt : Integrable (fun z => f z * |S z|) (volume.restrict QR) :=
    hfH.integrable_mul hSQR.norm
  have hAbsFSInt : Integrable (fun z => |f z| * |S z|) (volume.restrict QR) := by
    change Integrable (fun z => |f z| * |S z|)
      (volume.restrict (GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)))
    convert hfH.norm.integrable_mul hSQR.norm using 1
  have hCrossNoAbs :
      ∫ z, f z * |S z| ∂(volume.restrict QR) ≤
        ∫ z, |f z| * |S z| ∂(volume.restrict QR) := by
    apply integral_mono_ae hfSInt hAbsFSInt
    filter_upwards [hnonneg] with z hz
    simp [abs_of_nonneg hz]
  have hCrossBound :
      ∫ z, |f z| * |S z| ∂(volume.restrict QR) ≤ a * b := by
    simpa [a, b] using fBoundsIntegralProduct hfH hSQR
  have hSourceBound :
      ∫ z in QR, f z ^ 2 + f z * |S z| ∂volume ≤ (a + b) ^ 2 := by
    have hfsq := fBoundsRealL2IntegralEq f hfH
    calc
      ∫ z in QR, f z ^ 2 + f z * |S z| ∂volume =
          (∫ z, f z ^ 2 ∂(volume.restrict QR)) +
            ∫ z, f z * |S z| ∂(volume.restrict QR) := by
        rw [integral_add hfSqInt hfSInt]
      _ ≤ a ^ 2 + a * b := by
        rw [hfsq]
        exact add_le_add (le_of_eq rfl) (hCrossNoAbs.trans hCrossBound)
      _ ≤ (a + b) ^ 2 := by nlinarith
  have hEnergyEstimate := hEnergy u R hu huR z₀ A B S f Gf hcoef hHorig hsubG
    hnonneg
  let F₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if z.1 < 0 then χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (Gf z)) -
      f z • GKEK.gradP χ z else 0
  let F₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z.1 < 0 then -inner ℝ (A z (Gf z)) (GKEK.gradP χ z) +
      χ z * inner ℝ (B z) (Gf z) + χ z * S z +
        f z * GKEK.kineticTransport χ z else 0
  let K := fBoundsSupportBox (d := d) s
  have hKQu : K ⊆ Qu := by
    simpa [K, Qu] using fBoundsSupportBoxSubsetCylinder (d := d) hs hsU
  have hMarginClosed : IsClosed (fBoundsMarginBox (d := d) s) :=
    fBoundsMarginBoxClosed (d := d) s
  have hχsupportClosed : Function.support χ ⊆ fBoundsMarginBox (d := d) s := by
    intro z hz
    have hm := hχsupport hz
    exact ⟨le_of_lt hm.1, le_of_lt hm.2.1, le_of_lt hm.2.2⟩
  have hχtsupp : tsupport χ ⊆ fBoundsMarginBox (d := d) s := by
    rw [tsupport]
    exact closure_minimal hχsupportClosed hMarginClosed
  have hnotTsuppPastQu : ∀ z, z.1 < 0 → z ∉ Qu → z ∉ tsupport χ := by
    intro z htime hnotQu htsupp
    have hm := hχtsupp htsupp
    have hK' : z ∈ K := by
      change z.1 ∈ Set.Icc (-s ^ 2) 0 ∧ z.2 ∈ fBoundsPhaseBox s
      exact ⟨⟨hm.1, le_of_lt htime⟩, ⟨hm.2.1, hm.2.2⟩⟩
    exact hnotQu (hKQu hK')
  have hχzeroPast : ∀ z, z.1 < 0 → z ∉ Qu → χ z = 0 := by
    intro z htime hnotQu
    exact image_eq_zero_of_notMem_tsupport (hnotTsuppPastQu z htime hnotQu)
  have hderivzeroPast : ∀ z, z.1 < 0 → z ∉ Qu →
      GKEK.gradP χ z = 0 ∧ GKEK.gradQ χ z = 0 ∧ GKEK.dT χ z = 0 := by
    intro z htime hnotQu
    exact fBoundsDerivativesZeroOutsideSupport χ hχsmooth z
      (hnotTsuppPastQu z htime hnotQu)
  have hF₁eq : Qu.indicator F₁ = F₁ := by
    funext z
    by_cases hz : z ∈ Qu
    · simp [F₁, hz]
    · by_cases htime : z.1 < 0
      · have hderiv := hderivzeroPast z htime hz
        simp [F₁, hz, htime, hχzeroPast z htime hz, hderiv.1]
      · simp [F₁, hz, htime]
  have hF₂eq : Qu.indicator F₂ = F₂ := by
    funext z
    by_cases hz : z ∈ Qu
    · simp [F₂, hz]
    · by_cases htime : z.1 < 0
      · have hderiv := hderivzeroPast z htime hz
        simp [F₂, hz, htime, hχzeroPast z htime hz,
          hderiv.1, hderiv.2.1, hderiv.2.2, GKEK.kineticTransport]
      · simp [F₂, hz, htime]
  have hQuQR : Qu ⊆ QR := by
    simpa [Qu, QR] using fBoundsCenteredCylinderSubset (d := d) hu huR
  have hQuQRmeasure : volume.restrict Qu ≤ volume.restrict QR :=
    Measure.restrict_mono hQuQR le_rfl
  have hGQu : MemLp Gf 2 (volume.restrict Qu) :=
    hGQR.mono_measure hQuQRmeasure
  have hfQu : MemLp f 2 (volume.restrict Qu) := hfH.mono_measure hQuQRmeasure
  have hSQu : MemLp S 2 (volume.restrict Qu) := hSQR.mono_measure hQuQRmeasure
  let g : ℝ := (eLpNorm Gf (2 : ℝ≥0∞) (volume.restrict Qu)).toReal
  have hgSq : g ^ 2 = ∫ z in Qu, ‖Gf z‖ ^ 2 := by
    have hnorm := fBoundsL2NormAsIntegral Gf hGQu
    have hroot : Real.sqrt (∫ z in Qu, ‖Gf z‖ ^ 2) = g := by
      simpa [g, Real.sqrt_eq_rpow] using hnorm
    have hnonneg : 0 ≤ ∫ z in Qu, ‖Gf z‖ ^ 2 :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => sq_nonneg ‖Gf z‖)
    calc
      g ^ 2 = Real.sqrt (∫ z in Qu, ‖Gf z‖ ^ 2) ^ 2 := by rw [hroot]
      _ = ∫ z in Qu, ‖Gf z‖ ^ 2 := Real.sq_sqrt hnonneg
  let Er : ℝ := 1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) + 1 / ((R - r) * r)
  have hEnergyFactor :
      1 + (R - u)⁻¹ ^ 2 + R / ((R - u) * u ^ 2) + 1 / ((R - u) * u) ≤ 16 * Er := by
    simpa [Er] using localizedForcingBoundsEnergyFactor hr hrR huEq
  have hEr : 1 ≤ Er := by
    dsimp [Er]
    have hthird : 0 ≤ R / ((R - r) * r ^ 2) := by positivity
    have hfourth : 0 ≤ 1 / ((R - r) * r) := by positivity
    linarith [sq_nonneg ((R - r)⁻¹)]
  have hEnergyBound : ∫ z in Qu, ‖Gf z‖ ^ 2 ≤ 16 * CE * Er * (a + b) ^ 2 := by
    have hEpos : 0 ≤ CE * (1 + (R - u)⁻¹ ^ 2 + R / ((R - u) * u ^ 2) +
        1 / ((R - u) * u)) := by positivity
    calc
      ∫ z in Qu, ‖Gf z‖ ^ 2 ≤
          CE * (1 + (R - u)⁻¹ ^ 2 + R / ((R - u) * u ^ 2) +
            1 / ((R - u) * u)) * (a + b) ^ 2 :=
        hEnergyEstimate.trans (mul_le_mul_of_nonneg_left hSourceBound hEpos)
      _ ≤ 16 * CE * Er * (a + b) ^ 2 := by
        have hcoeff := mul_le_mul_of_nonneg_left hEnergyFactor (by positivity : 0 ≤ CE)
        have hscaled := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (a + b))
        calc
          _ ≤ CE * (16 * Er) * (a + b) ^ 2 := hscaled
          _ = 16 * CE * Er * (a + b) ^ 2 := by ring
  have hg : g ≤ 4 * (1 + CE) * Er * (a + b) := by
    have hg0 : 0 ≤ g := by dsimp [g]; positivity
    have hright0 : 0 ≤ 4 * (1 + CE) * Er * (a + b) := by positivity
    have hg2 : g ^ 2 ≤ 16 * CE * Er * (a + b) ^ 2 := by
      calc
        g ^ 2 = ∫ z in Qu, ‖Gf z‖ ^ 2 := hgSq
        _ ≤ 16 * CE * Er * (a + b) ^ 2 := hEnergyBound
    have hCE : CE ≤ (1 + CE) ^ 2 := by linarith only [sq_nonneg CE, hCE]
    have hErSq : Er ≤ Er ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_right (by linarith only [hEr]) hEr
    have hprod := mul_le_mul hCE hErSq (by positivity : 0 ≤ Er) (by positivity)
    have hcoeff : 16 * CE * Er ≤ (4 * (1 + CE) * Er) ^ 2 := by linarith only [hprod]
    have hfull := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (a + b))
    refine le_of_sq_le_sq (hg2.trans ?_) hright0
    rw [mul_pow]
    exact hfull
  have hderivMeas := fBoundsCutoffDerivativesMeasurable χ hχsmooth
  have hχsm : AEStronglyMeasurable χ (volume.restrict Qu) :=
    hχsmooth.continuous.measurable.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hGsm : AEStronglyMeasurable Gf (volume.restrict Qu) := hGQu.aestronglyMeasurable
  have hfsm : AEStronglyMeasurable f (volume.restrict Qu) := hfQu.aestronglyMeasurable
  have hAQRsm : AEStronglyMeasurable A (volume.restrict Qu) :=
    hcoef.2.2.1.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hBQRsm : AEStronglyMeasurable B (volume.restrict Qu) :=
    hcoef.2.2.2.1.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hSQRsm : AEStronglyMeasurable S (volume.restrict Qu) := hSQu.aestronglyMeasurable
  have hgradPsm : AEStronglyMeasurable (GKEK.gradP χ) (volume.restrict Qu) :=
    hderivMeas.1.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hgradQsm : AEStronglyMeasurable (GKEK.gradQ χ) (volume.restrict Qu) :=
    hderivMeas.2.1.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hdTsm : AEStronglyMeasurable (GKEK.dT χ) (volume.restrict Qu) :=
    hderivMeas.2.2.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hAminusSm : AEStronglyMeasurable
      (fun z => A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (volume.restrict Qu) := by
    exact hAQRsm.sub (Measurable.aestronglyMeasurable (by fun_prop))
  have hAminusGsm : AEStronglyMeasurable
      (fun z => (A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (Gf z))
      (volume.restrict Qu) := by
    simpa only [ContinuousLinearMap.apply_apply] using
      ContinuousLinearMap.aestronglyMeasurable_comp₂
        (ContinuousLinearMap.apply ℝ (GKEK.Pos d)) hGsm hAminusSm
  have hF₁baseSm : AEStronglyMeasurable
      (fun z => χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (Gf z)) -
        f z • GKEK.gradP χ z) (volume.restrict Qu) :=
    (hχsm.smul hAminusGsm).sub (hfsm.smul hgradPsm)
  have hPastMeas : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 < 0} :=
    measurableSet_lt measurable_fst measurable_const
  have hF₁QRsm : AEStronglyMeasurable F₁ (volume.restrict Qu) := by
    change AEStronglyMeasurable
      ({z : ℝ × GKEK.Phase d | z.1 < 0}.indicator (fun z =>
        χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (Gf z)) -
          f z • GKEK.gradP χ z)) (volume.restrict Qu)
    exact hF₁baseSm.indicator₀ hPastMeas.nullMeasurableSet
  have hAGsm : AEStronglyMeasurable (fun z => A z (Gf z)) (volume.restrict Qu) := by
    simpa only [ContinuousLinearMap.apply_apply] using
      ContinuousLinearMap.aestronglyMeasurable_comp₂
        (ContinuousLinearMap.apply ℝ (GKEK.Pos d)) hGsm hAQRsm
  have hAGdotSm : AEStronglyMeasurable
      (fun z => inner ℝ (A z (Gf z)) (GKEK.gradP χ z)) (volume.restrict Qu) :=
    ContinuousLinearMap.aestronglyMeasurable_comp₂ (innerSL ℝ) hAGsm hgradPsm
  have hBGdotSm : AEStronglyMeasurable
      (fun z => inner ℝ (B z) (Gf z)) (volume.restrict Qu) :=
    ContinuousLinearMap.aestronglyMeasurable_comp₂ (innerSL ℝ) hBQRsm hGsm
  have hPmeas : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    fun_prop [GKEK.Phase.p]
  have hTransportSm : AEStronglyMeasurable (GKEK.kineticTransport χ)
      (volume.restrict Qu) := by
    change AEStronglyMeasurable
      (fun z => GKEK.dT χ z + inner ℝ z.2.p (GKEK.gradQ χ z))
      (volume.restrict Qu)
    exact hdTsm.add (ContinuousLinearMap.aestronglyMeasurable_comp₂ (innerSL ℝ)
      (hPmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hgradQsm)
  have hχSsm : AEStronglyMeasurable (fun z => χ z * S z) (volume.restrict Qu) :=
    hχsm.mul hSQRsm
  have hfTsm : AEStronglyMeasurable (fun z => f z * GKEK.kineticTransport χ z)
      (volume.restrict Qu) := hfsm.mul hTransportSm
  have hF₂baseSm : AEStronglyMeasurable
      (fun z => -inner ℝ (A z (Gf z)) (GKEK.gradP χ z) +
        χ z * inner ℝ (B z) (Gf z) + χ z * S z +
        f z * GKEK.kineticTransport χ z) (volume.restrict Qu) := by
    exact ((hAGdotSm.neg.add (hχsm.mul hBGdotSm)).add hχSsm).add hfTsm
  have hF₂QRsm : AEStronglyMeasurable F₂ (volume.restrict Qu) := by
    change AEStronglyMeasurable
      ({z : ℝ × GKEK.Phase d | z.1 < 0}.indicator (fun z =>
        -inner ℝ (A z (Gf z)) (GKEK.gradP χ z) +
          χ z * inner ℝ (B z) (Gf z) + χ z * S z +
          f z * GKEK.kineticTransport χ z)) (volume.restrict Qu)
    exact hF₂baseSm.indicator₀ hPastMeas.nullMeasurableSet
  let T : ℝ := (R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2
  let M₁ : ℝ × GKEK.Phase d → ℝ := fun z =>
    (Λ + 1) * ‖Gf z‖ + Cχ / (R - r) * |f z|
  let M₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
    (Λ * Cχ / (R - r) + Λ) * ‖Gf z‖ + Cχ * T * |f z| + |S z|
  have hM₁ : MemLp M₁ 2 (volume.restrict Qu) := by
    have hsum := (hGQu.norm.const_mul (Λ + 1)).add
      (hfQu.norm.const_mul (Cχ / (R - r)))
    have hEq : M₁ = (fun z => (Λ + 1) * ‖Gf z‖) +
        (fun z => Cχ / (R - r) * |f z|) := by
      funext z
      rfl
    rw [hEq]
    exact hsum
  have hM₂ : MemLp M₂ 2 (volume.restrict Qu) := by
    have hsum₁ := (hGQu.norm.const_mul (Λ * Cχ / (R - r) + Λ)).add
      (hfQu.norm.const_mul (Cχ * T))
    have hsum₂ := hsum₁.add hSQu.norm
    have hEq : M₂ = (fun z => (Λ * Cχ / (R - r) + Λ) * ‖Gf z‖) +
        (fun z => Cχ * T * |f z|) + (fun z => |S z|) := by
      funext z
      rfl
    rw [hEq]
    exact hsum₂
  have hTnonneg : 0 ≤ T := by dsimp [T]; positivity
  have hAopQu : ∀ᵐ z ∂volume.restrict Qu, ‖A z‖ ≤ Λ :=
    ae_restrict_of_ae_restrict_of_subset hQuQR hAopQR
  have hBboundQu : ∀ᵐ z ∂volume.restrict Qu, ‖B z‖ ≤ Λ :=
    ae_restrict_of_ae_restrict_of_subset hQuQR hBboundQR
  have hF₁point : ∀ᵐ z ∂volume.restrict Qu, ‖F₁ z‖ ≤ M₁ z := by
    filter_upwards [hAopQu] with z hAopz
    by_cases hz : z ∈ Qu
    · by_cases ht : z.1 < 0
      · have hχabs : |χ z| ≤ 1 := abs_le.mpr ⟨by linarith [(hχrange z).1], (hχrange z).2⟩
        have hAminus : ‖A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)‖ ≤ Λ + 1 := by
          calc
            ‖A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)‖ ≤
                ‖A z‖ + ‖ContinuousLinearMap.id ℝ (GKEK.Pos d)‖ := norm_sub_le _ _
            _ ≤ Λ + 1 := by simpa using add_le_add hAopz ContinuousLinearMap.norm_id_le
        have hAg : ‖(A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (Gf z)‖ ≤
            (Λ + 1) * ‖Gf z‖ := by
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hAminus (norm_nonneg _))
        have hgrad : ‖GKEK.gradP χ z‖ ≤ Cχ / (R - r) := hχgrad z
        simp only [F₁, ite_eq_left ht, ge_iff_le]
        calc
          _ ≤ ‖χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (Gf z))‖ +
              ‖f z • GKEK.gradP χ z‖ := norm_sub_le _ _
          _ = |χ z| * ‖(A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (Gf z)‖ +
              |f z| * ‖GKEK.gradP χ z‖ := by simp [norm_smul, Real.norm_eq_abs]
          _ ≤ (Λ + 1) * ‖Gf z‖ + Cχ / (R - r) * |f z| := by
            apply add_le_add
            · calc
                _ ≤ |χ z| * ((Λ + 1) * ‖Gf z‖) :=
                  mul_le_mul_of_nonneg_left hAg (abs_nonneg _)
                _ ≤ 1 * ((Λ + 1) * ‖Gf z‖) :=
                  mul_le_mul_of_nonneg_right hχabs (by positivity)
                _ = (Λ + 1) * ‖Gf z‖ := by ring
            · calc
                _ ≤ |f z| * (Cχ / (R - r)) :=
                  mul_le_mul_of_nonneg_left hgrad (abs_nonneg _)
                _ = Cχ / (R - r) * |f z| := by ring
          _ = M₁ z := by rfl
      · have hM₁nonneg : 0 ≤ M₁ z := by dsimp [M₁]; positivity
        simpa [F₁, ht] using hM₁nonneg
    · have hM₁nonneg : 0 ≤ M₁ z := by dsimp [M₁]; positivity
      by_cases ht : z.1 < 0
      · have hderiv := hderivzeroPast z ht hz
        simpa [F₁, ht, hχzeroPast z ht hz, hderiv.1] using hM₁nonneg
      · simpa [F₁, ht] using hM₁nonneg
  have hF₂point : ∀ᵐ z ∂volume.restrict Qu, |F₂ z| ≤ M₂ z := by
    filter_upwards [hAopQu, hBboundQu] with z hAopz hBz
    by_cases hz : z ∈ Qu
    · by_cases ht : z.1 < 0
      · have hχabs : |χ z| ≤ 1 := abs_le.mpr ⟨by linarith [(hχrange z).1], (hχrange z).2⟩
        have hAG : ‖A z (Gf z)‖ ≤ Λ * ‖Gf z‖ := by
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hAopz (norm_nonneg _))
        have hfirst : |inner ℝ (A z (Gf z)) (GKEK.gradP χ z)| ≤
            Λ * ‖Gf z‖ * (Cχ / (R - r)) := by
          calc
            _ ≤ ‖A z (Gf z)‖ * ‖GKEK.gradP χ z‖ := abs_real_inner_le_norm _ _
            _ ≤ Λ * ‖Gf z‖ * ‖GKEK.gradP χ z‖ :=
              mul_le_mul_of_nonneg_right hAG (norm_nonneg _)
            _ ≤ Λ * ‖Gf z‖ * (Cχ / (R - r)) :=
              mul_le_mul_of_nonneg_left (hχgrad z) (by positivity)
        have hsecond : |χ z * inner ℝ (B z) (Gf z)| ≤ Λ * ‖Gf z‖ := by
          calc
            _ = |χ z| * |inner ℝ (B z) (Gf z)| := by rw [abs_mul]
            _ ≤ 1 * (‖B z‖ * ‖Gf z‖) := by
              exact mul_le_mul hχabs
                ((abs_real_inner_le_norm _ _).trans (by simp)) (abs_nonneg _)
                (by positivity)
            _ ≤ 1 * (Λ * ‖Gf z‖) := by gcongr
            _ = Λ * ‖Gf z‖ := by ring
        have hthird : |χ z * S z| ≤ |S z| := by
          calc
            _ = |χ z| * |S z| := abs_mul _ _
            _ ≤ 1 * |S z| := mul_le_mul_of_nonneg_right hχabs (abs_nonneg _)
            _ = |S z| := by ring
        have hfourth : |f z * GKEK.kineticTransport χ z| ≤ Cχ * T * |f z| := by
          calc
            _ = |f z| * |GKEK.kineticTransport χ z| := abs_mul _ _
            _ ≤ |f z| * (Cχ * T) :=
              mul_le_mul_of_nonneg_left (hχtransport z) (abs_nonneg _)
            _ = Cχ * T * |f z| := by ring
        have htriangle :
            |(-inner ℝ (A z (Gf z)) (GKEK.gradP χ z) +
              χ z * inner ℝ (B z) (Gf z) + χ z * S z) +
              f z * GKEK.kineticTransport χ z| ≤
            |inner ℝ (A z (Gf z)) (GKEK.gradP χ z)| +
              |χ z * inner ℝ (B z) (Gf z)| + |χ z * S z| +
              |f z * GKEK.kineticTransport χ z| := by
          simpa [add_assoc, abs_neg] using fBoundsAbsFourSum
            (-(inner ℝ (A z (Gf z)) (GKEK.gradP χ z)))
            (χ z * inner ℝ (B z) (Gf z)) (χ z * S z)
            (f z * GKEK.kineticTransport χ z)
        have hsum :
            |inner ℝ (A z (Gf z)) (GKEK.gradP χ z)| +
              |χ z * inner ℝ (B z) (Gf z)| + |χ z * S z| +
              |f z * GKEK.kineticTransport χ z| ≤
            Λ * ‖Gf z‖ * (Cχ / (R - r)) + Λ * ‖Gf z‖ +
              Cχ * T * |f z| + |S z| := by
          calc
            _ = (|inner ℝ (A z (Gf z)) (GKEK.gradP χ z)| +
                |χ z * inner ℝ (B z) (Gf z)|) +
                (|f z * GKEK.kineticTransport χ z| + |χ z * S z|) := by ring
            _ ≤ (Λ * ‖Gf z‖ * (Cχ / (R - r)) + Λ * ‖Gf z‖) +
                (Cχ * T * |f z| + |S z|) :=
              add_le_add (add_le_add hfirst hsecond) (add_le_add hfourth hthird)
            _ = _ := by ring
        change |F₂ z| ≤ M₂ z
        dsimp [F₂]
        rw [ite_eq_left ht]
        calc
          _ ≤ _ := htriangle.trans hsum
          _ = M₂ z := by dsimp [M₂, T]; ring
      · have hM₂nonneg : 0 ≤ M₂ z := by dsimp [M₂, T]; positivity
        simpa [F₂, ht] using hM₂nonneg
    · have hM₂nonneg : 0 ≤ M₂ z := by dsimp [M₂, T]; positivity
      by_cases ht : z.1 < 0
      · have hderiv := hderivzeroPast z ht hz
        simpa [F₂, ht, hχzeroPast z ht hz, hderiv.1, hderiv.2.1,
          hderiv.2.2, GKEK.kineticTransport] using hM₂nonneg
      · simpa [F₂, ht] using hM₂nonneg
  have hF₁Qu : MemLp F₁ 2 (volume.restrict Qu) := hM₁.mono' hF₁QRsm hF₁point
  have hF₂Qu : MemLp F₂ 2 (volume.restrict Qu) := by
    simpa [Real.norm_eq_abs] using hM₂.mono' hF₂QRsm hF₂point
  have hQuMeasure := GKEK.Internal.Regularity.centered_kinetic_cylinder_measure
    (d := d) u hu
  letI fBoundsQuFinite : IsFiniteMeasure (volume.restrict Qu) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ]
    simpa [Qu] using hQuMeasure.2⟩
  have hQuMeas : MeasurableSet Qu := fBoundsCylinderMeasurable u hu z₀
  have hF₁globalMem : MemLp F₁ 2 volume := by
    rw [← hF₁eq]
    exact (memLp_indicator_iff_restrict hQuMeas.nullMeasurableSet).2 hF₁Qu
  have hF₂globalMem : MemLp F₂ 2 volume := by
    rw [← hF₂eq]
    exact (memLp_indicator_iff_restrict hQuMeas.nullMeasurableSet).2 hF₂Qu
  have hF₁support : Function.support F₁ ⊆ Qu := by
    intro z hz
    by_contra hzQu
    have hzero : F₁ z = 0 := by
      simpa [hzQu] using (congrFun hF₁eq z).symm
    exact hz hzero
  have hF₂support : Function.support F₂ ⊆ Qu := by
    intro z hz
    by_contra hzQu
    have hzero : F₂ z = 0 := by
      simpa [hzQu] using (congrFun hF₂eq z).symm
    exact hz hzero
  have hF₁localL1 : MemLp F₁ 1 (volume.restrict Qu) :=
    hF₁Qu.mono_exponent (by norm_num)
  have hF₂localL1 : MemLp F₂ 1 (volume.restrict Qu) :=
    hF₂Qu.mono_exponent (by norm_num)
  have hF₁globalInt : Integrable F₁ volume := by
    apply (integrableOn_iff_integrable_of_support_subset hF₁support).mp
    exact memLp_one_iff_integrable.mp hF₁localL1
  have hF₂globalInt : Integrable F₂ volume := by
    apply (integrableOn_iff_integrable_of_support_subset hF₂support).mp
    exact memLp_one_iff_integrable.mp hF₂localL1
  have hnotTsuppPastK : ∀ z, z.1 < 0 → z ∉ K → z ∉ tsupport χ := by
    intro z htime hnotK htsupp
    have hm := hχtsupp htsupp
    have hK' : z ∈ K := by
      change z.1 ∈ Set.Icc (-s ^ 2) 0 ∧ z.2 ∈ fBoundsPhaseBox s
      exact ⟨⟨hm.1, le_of_lt htime⟩, ⟨hm.2.1, hm.2.2⟩⟩
    exact hnotK hK'
  have hχzeroPastK : ∀ z, z.1 < 0 → z ∉ K → χ z = 0 := by
    intro z htime hnotK
    exact image_eq_zero_of_notMem_tsupport (hnotTsuppPastK z htime hnotK)
  have hderivzeroPastK : ∀ z, z.1 < 0 → z ∉ K →
      GKEK.gradP χ z = 0 ∧ GKEK.gradQ χ z = 0 ∧ GKEK.dT χ z = 0 := by
    intro z htime hnotK
    exact fBoundsDerivativesZeroOutsideSupport χ hχsmooth z
      (hnotTsuppPastK z htime hnotK)
  have hF₁zeroOutsideK : ∀ z, z ∉ K → F₁ z = 0 := by
    intro z hnotK
    by_cases htime : z.1 < 0
    · have hderiv := hderivzeroPastK z htime hnotK
      simp [F₁, htime, hχzeroPastK z htime hnotK, hderiv.1]
    · simp [F₁, htime]
  have hF₂zeroOutsideK : ∀ z, z ∉ K → F₂ z = 0 := by
    intro z hnotK
    by_cases htime : z.1 < 0
    · have hderiv := hderivzeroPastK z htime hnotK
      simp [F₂, htime, hχzeroPastK z htime hnotK,
        hderiv.1, hderiv.2.1, hderiv.2.2, GKEK.kineticTransport]
    · simp [F₂, htime]
  have hF₁supportK : Function.support F₁ ⊆ K := by
    intro z hz
    by_contra hnotK
    exact hz (hF₁zeroOutsideK z hnotK)
  have hF₂supportK : Function.support F₂ ⊆ K := by
    intro z hz
    by_contra hnotK
    exact hz (hF₂zeroOutsideK z hnotK)
  have hF₁normRestrict : (eLpNorm F₁ 2 volume).toReal =
      (eLpNorm F₁ 2 (volume.restrict Qu)).toReal := by
    calc
      (eLpNorm F₁ 2 volume).toReal =
          (eLpNorm (Qu.indicator F₁) 2 volume).toReal := by rw [hF₁eq]
      _ = (eLpNorm F₁ 2 (volume.restrict Qu)).toReal := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hQuMeas.nullMeasurableSet]
  have hF₂normRestrict : (eLpNorm F₂ 2 volume).toReal =
      (eLpNorm F₂ 2 (volume.restrict Qu)).toReal := by
    calc
      (eLpNorm F₂ 2 volume).toReal =
          (eLpNorm (Qu.indicator F₂) 2 volume).toReal := by rw [hF₂eq]
      _ = (eLpNorm F₂ 2 (volume.restrict Qu)).toReal := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hQuMeas.nullMeasurableSet]
  have hF₁mono : eLpNorm F₁ 2 (volume.restrict Qu) ≤
      eLpNorm M₁ 2 (volume.restrict Qu) :=
    eLpNorm_mono_ae_real hF₁Qu.aestronglyMeasurable hF₁point
  have hF₂mono : eLpNorm F₂ 2 (volume.restrict Qu) ≤
      eLpNorm M₂ 2 (volume.restrict Qu) := by
    apply eLpNorm_mono_ae_real hF₂Qu.aestronglyMeasurable
    filter_upwards [hF₂point] with z hz
    simpa [Real.norm_eq_abs] using hz
  have hF₁toM₁ : (eLpNorm F₁ 2 (volume.restrict Qu)).toReal ≤
      (eLpNorm M₁ 2 (volume.restrict Qu)).toReal :=
    ENNReal.toReal_mono hM₁.eLpNorm_ne_top hF₁mono
  have hF₂toM₂ : (eLpNorm F₂ 2 (volume.restrict Qu)).toReal ≤
      (eLpNorm M₂ 2 (volume.restrict Qu)).toReal :=
    ENNReal.toReal_mono hM₂.eLpNorm_ne_top hF₂mono
  have haQu : (eLpNorm f 2 (volume.restrict Qu)).toReal ≤ a := by
    dsimp [a]
    exact ENNReal.toReal_mono hfH.eLpNorm_ne_top
      (eLpNorm_mono_measure f hQuQRmeasure)
  have hbQu : (eLpNorm S 2 (volume.restrict Qu)).toReal ≤ b := by
    dsimp [b]
    exact ENNReal.toReal_mono hSQR.eLpNorm_ne_top
      (eLpNorm_mono_measure S hQuQRmeasure)
  have hscaleG (c : ℝ) (hc : 0 ≤ c) :
      lpNorm (fun z => c * ‖Gf z‖) 2 (volume.restrict Qu) = c * g := by
    change lpNorm (c • fun z => ‖Gf z‖) 2 (volume.restrict Qu) = c * g
    rw [lpNorm_const_smul, lpNorm_norm hGQu.aestronglyMeasurable,
      ← toReal_eLpNorm]
    dsimp [g]
    simp [abs_of_nonneg hc]
  have hscaleF (c : ℝ) (hc : 0 ≤ c) :
      lpNorm (fun z => c * |f z|) 2 (volume.restrict Qu) =
        c * (eLpNorm f 2 (volume.restrict Qu)).toReal := by
    change lpNorm (c • fun z => |f z|) 2 (volume.restrict Qu) = _
    have hnormF : lpNorm (fun z => |f z|) 2 (volume.restrict Qu) =
        lpNorm f 2 (volume.restrict Qu) := by
      have hEq : (fun z => |f z|) = fun z => ‖f z‖ := by
        funext z
        rw [Real.norm_eq_abs]
      rw [hEq, lpNorm_norm hfQu.aestronglyMeasurable]
    rw [lpNorm_const_smul, hnormF, ← toReal_eLpNorm]
    simp [abs_of_nonneg hc]
  have hM₁norm : (eLpNorm M₁ 2 (volume.restrict Qu)).toReal ≤
      (Λ + 1) * g + Cχ / (R - r) * (eLpNorm f 2 (volume.restrict Qu)).toReal := by
    rw [toReal_eLpNorm]
    change lpNorm ((fun z => (Λ + 1) * ‖Gf z‖) +
      (fun z => Cχ / (R - r) * |f z|)) 2 (volume.restrict Qu) ≤ _
    calc
      _ ≤ lpNorm (fun z => (Λ + 1) * ‖Gf z‖) 2 (volume.restrict Qu) +
          lpNorm (fun z => Cχ / (R - r) * |f z|) 2 (volume.restrict Qu) :=
        lpNorm_add_le (hGQu.norm.const_mul (Λ + 1)) (by norm_num)
      _ = _ := by
        rw [hscaleG (Λ + 1) (by linarith [hΛ]),
          hscaleF (Cχ / (R - r)) (by positivity)]
  have hcG : 0 ≤ Λ * Cχ / (R - r) + Λ := by positivity
  have hcf : 0 ≤ Cχ * T := mul_nonneg hCχ.le hTnonneg
  have hM₂norm : (eLpNorm M₂ 2 (volume.restrict Qu)).toReal ≤
      (Λ * Cχ / (R - r) + Λ) * g + Cχ * T *
        (eLpNorm f 2 (volume.restrict Qu)).toReal +
          (eLpNorm S 2 (volume.restrict Qu)).toReal := by
    simpa [M₂, T] using
      (localized_forcing_lpNorm_two_majorant hGQu hfQu hSQu hcG hcf)
  have hM₁norm' : (eLpNorm M₁ 2 (volume.restrict Qu)).toReal ≤
      (Λ + 1) * g + Cχ / (R - r) * a := by
    calc
      _ ≤ (Λ + 1) * g + Cχ / (R - r) *
          (eLpNorm f 2 (volume.restrict Qu)).toReal := hM₁norm
      _ ≤ (Λ + 1) * g + Cχ / (R - r) * a :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left haQu (by positivity))
  have hM₂norm' : (eLpNorm M₂ 2 (volume.restrict Qu)).toReal ≤
      (Λ * Cχ / (R - r) + Λ) * g + Cχ * T * a + b := by
    calc
      _ ≤ (Λ * Cχ / (R - r) + Λ) * g + Cχ * T *
          (eLpNorm f 2 (volume.restrict Qu)).toReal +
            (eLpNorm S 2 (volume.restrict Qu)).toReal := hM₂norm
      _ ≤ (Λ * Cχ / (R - r) + Λ) * g + Cχ * T * a + b :=
        add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left haQu hcf)) hbQu
  have hmajorant := localized_forcing_majorant_le hr hrR hCE.le hΛ hCχ.le ha hb hg
  have hL2 : (eLpNorm F₁ 2 volume).toReal + (eLpNorm F₂ 2 volume).toReal ≤
      10000 * (1 + CE) * (1 + |Λ|) ^ 2 * max 1 Cχ *
        ((1 + (R - r)⁻¹) * Er) * (a + b) := by
    rw [hF₁normRestrict, hF₂normRestrict]
    calc
      _ ≤ (eLpNorm M₁ 2 (volume.restrict Qu)).toReal +
          (eLpNorm M₂ 2 (volume.restrict Qu)).toReal :=
        add_le_add hF₁toM₁ hF₂toM₂
      _ ≤ ((Λ + 1) * g + Cχ / (R - r) * a) +
          ((Λ * Cχ / (R - r) + Λ) * g + Cχ * T * a + b) :=
        add_le_add hM₁norm' hM₂norm'
      _ ≤ 10000 * (1 + CE) * (1 + |Λ|) ^ 2 * max 1 Cχ *
          ((1 + (R - r)⁻¹) * Er) * (a + b) := hmajorant
  let D : ℝ := 2 ^ d * R ^ (2 * d + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpow : 2 ^ (2 * d) * s ^ (4 * d + 2) =
      (2 ^ d * s ^ (2 * d + 1)) ^ 2 := by
    have h₂ : 2 * d = d * 2 := by omega
    have hs : 4 * d + 2 = (2 * d + 1) * 2 := by omega
    rw [h₂, hs, pow_mul, pow_mul]
    ring
  have hbase : 2 ^ d * s ^ (2 * d + 1) ≤ 2 ^ d * R ^ (2 * d + 1) := by
    gcongr
  have hboxVolume : volume K ≤ ENNReal.ofReal (D ^ 2) := by
    calc
      volume K ≤ ENNReal.ofReal (2 ^ (2 * d) * s ^ (4 * d + 2)) :=
        fBoundsSupportBoxVolume hs
      _ ≤ ENNReal.ofReal (D ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hpow]
        dsimp [D]
        have hbase0 : 0 ≤ 2 ^ d * s ^ (2 * d + 1) := by positivity
        have hbaseR0 : 0 ≤ 2 ^ d * R ^ (2 * d + 1) := by positivity
        simpa only [pow_two] using
          (mul_le_mul hbase hbase hbase0 hbaseR0)
  have hF₁L1 : (∫ z, ‖F₁ z‖ ∂volume) ≤
      D * (eLpNorm F₁ 2 volume).toReal :=
    integral_norm_le_of_support_measure_le_sq hF₁supportK hF₁globalMem hD hboxVolume
  have hF₂L1 : (∫ z, |F₂ z| ∂volume) ≤
      D * (eLpNorm F₂ 2 volume).toReal := by
    simpa [Real.norm_eq_abs] using
      (integral_norm_le_of_support_measure_le_sq
        hF₂supportK hF₂globalMem hD hboxVolume)
  have hL1 : (∫ z, ‖F₁ z‖ ∂volume) + (∫ z, |F₂ z| ∂volume) ≤
      2 ^ d * R ^ (2 * d + 1) *
        ((eLpNorm F₁ 2 volume).toReal + (eLpNorm F₂ 2 volume).toReal) := by
    calc
      _ ≤ D * (eLpNorm F₁ 2 volume).toReal +
          D * (eLpNorm F₂ 2 volume).toReal := add_le_add hF₁L1 hF₂L1
      _ = 2 ^ d * R ^ (2 * d + 1) *
          ((eLpNorm F₁ 2 volume).toReal + (eLpNorm F₂ 2 volume).toReal) := by
        dsimp [D]
        ring
  exact ⟨hF₁globalInt, hF₂globalInt, hF₁globalMem, hF₂globalMem,
    ⟨hL2, hL1⟩⟩

end GKEK.Internal.Regularity

end
