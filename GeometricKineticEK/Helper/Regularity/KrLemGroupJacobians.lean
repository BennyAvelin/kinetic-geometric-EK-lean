/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-! # Jacobians of the Kolmogorov group maps -/

@[expose] public section

namespace GKEK.Internal.Regularity

open scoped ContDiff

private abbrev GroupCoordinates (d : ℕ) := ℝ × GKEK.Pos d × GKEK.Pos d

private theorem det_id_add_comp_eq_one {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : W →ₗ[ℝ] V) (B : V →ₗ[ℝ] W) (hBA : B.comp A = 0) :
    LinearMap.det ((LinearMap.id : V →ₗ[ℝ] V) + A.comp B) = 1 := by
  classical
  let bV := Module.Free.chooseBasis ℝ V
  let bW := Module.Free.chooseBasis ℝ W
  let MA := LinearMap.toMatrix bW bV A
  let MB := LinearMap.toMatrix bV bW B
  have hsum : LinearMap.toMatrix bV bV
      ((LinearMap.id : V →ₗ[ℝ] V) + A.comp B) = 1 + MA * MB := by
    rw [map_add, LinearMap.toMatrix_id]
    rw [LinearMap.toMatrix_comp bV bW bV A B]
  have hzero : MB * MA = 0 := by
    rw [← LinearMap.toMatrix_comp bW bV bW B A, hBA]
    simp
  rw [← LinearMap.det_toMatrix bV, hsum, Matrix.det_one_add_mul_comm, hzero]
  simp

private def groupCoordinateEquiv (d : ℕ) :
    (ℝ × GKEK.Phase d) ≃ₗ[ℝ] GroupCoordinates d :=
  (LinearEquiv.refl ℝ ℝ).prodCongr
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d))

@[simp] private theorem groupCoordinateEquiv_apply {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    groupCoordinateEquiv d z = (z.1, (z.2.q, z.2.p)) := by
  change (z.1, z.2.ofLp) = (z.1, (z.2.q, z.2.p))
  congr 1

@[simp] private theorem groupCoordinateEquiv_symm_apply {d : ℕ}
    (x : GroupCoordinates d) :
    (groupCoordinateEquiv d).symm x =
      (x.1, GKEK.Phase.mk x.2.1 x.2.2) := rfl

private def groupCoordinateCLME (d : ℕ) :
    (ℝ × GKEK.Phase d) ≃L[ℝ] GroupCoordinates d :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d))

@[simp] private theorem groupCoordinateCLME_apply {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    groupCoordinateCLME d z = (z.1, (z.2.q, z.2.p)) :=
  groupCoordinateEquiv_apply z

@[simp] private theorem groupCoordinateCLME_symm_apply {d : ℕ}
    (x : GroupCoordinates d) :
    (groupCoordinateCLME d).symm x = (x.1, GKEK.Phase.mk x.2.1 x.2.2) :=
  groupCoordinateEquiv_symm_apply x

@[simp] private theorem phaseMk_qp {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
  rfl

private def timeCoordinate {d : ℕ} : GroupCoordinates d →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (GKEK.Pos d × GKEK.Pos d)

private def positionCoordinate {d : ℕ} : GroupCoordinates d →ₗ[ℝ] GKEK.Pos d :=
  (LinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    (LinearMap.snd ℝ ℝ (GKEK.Pos d × GKEK.Pos d))

private def momentumCoordinate {d : ℕ} : GroupCoordinates d →ₗ[ℝ] GKEK.Pos d :=
  (LinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    (LinearMap.snd ℝ ℝ (GKEK.Pos d × GKEK.Pos d))

private def positionInjection {d : ℕ} :
    GKEK.Pos d →ₗ[ℝ] GroupCoordinates d :=
  (LinearMap.inr ℝ ℝ (GKEK.Pos d × GKEK.Pos d)).comp
    (LinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))

private def leftShearA {d : ℕ} (a : ℝ × GKEK.Phase d) :
    ℝ →ₗ[ℝ] GroupCoordinates d :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (positionInjection a.2.p)

private def leftDerivative {d : ℕ} (a : ℝ × GKEK.Phase d) :
    GroupCoordinates d →ₗ[ℝ] GroupCoordinates d :=
  LinearMap.id + (leftShearA a).comp timeCoordinate

private def rightShearA {d : ℕ} (a : ℝ × GKEK.Phase d) :
    GKEK.Pos d →ₗ[ℝ] GroupCoordinates d :=
  positionInjection.comp (a.1 • (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))

private def rightDerivative {d : ℕ} (a : ℝ × GKEK.Phase d) :
    GroupCoordinates d →ₗ[ℝ] GroupCoordinates d :=
  LinearMap.id + (rightShearA a).comp momentumCoordinate

private def inverseShearA {d : ℕ} (z : GroupCoordinates d) :
    (ℝ × GKEK.Pos d) →ₗ[ℝ] GroupCoordinates d :=
  positionInjection.comp
    ((LinearMap.fst ℝ ℝ (GKEK.Pos d)).smulRight z.2.2 +
      z.1 • (LinearMap.snd ℝ ℝ (GKEK.Pos d)))

private def inverseShearB {d : ℕ} :
    GroupCoordinates d →ₗ[ℝ] (ℝ × GKEK.Pos d) :=
  timeCoordinate.prod momentumCoordinate

private def inverseCoordinateMap {d : ℕ} (x : GroupCoordinates d) :
    GroupCoordinates d :=
  (-x.1, (-x.2.1 + x.1 • x.2.2, -x.2.2))

private def leftCoordinateMap {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) : GroupCoordinates d :=
  groupCoordinateCLME d (GKEK.kolmogorovMul a ((groupCoordinateCLME d).symm x))

private theorem leftCoordinateMap_eq {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) :
    leftCoordinateMap a x =
      (a.1 + x.1, (a.2.q + x.2.1 + x.1 • a.2.p, a.2.p + x.2.2)) := by
  simp [leftCoordinateMap, GKEK.kolmogorovMul, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk, groupCoordinateCLME_symm_apply,
    add_comm]

private def rightCoordinateMap {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) : GroupCoordinates d :=
  groupCoordinateCLME d (GKEK.kolmogorovMul ((groupCoordinateCLME d).symm x) a)

private theorem rightCoordinateMap_eq {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) :
    rightCoordinateMap a x =
      (x.1 + a.1, (x.2.1 + a.2.q + a.1 • x.2.2, x.2.2 + a.2.p)) := by
  simp [rightCoordinateMap, GKEK.kolmogorovMul, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk, groupCoordinateCLME_symm_apply,
    add_comm]

private theorem inverseCoordinateMap_eq {d : ℕ} :
    inverseCoordinateMap (d := d) = fun x =>
      groupCoordinateCLME d (GKEK.kolmogorovInv ((groupCoordinateCLME d).symm x)) := by
  funext x
  simp [inverseCoordinateMap, GKEK.kolmogorovInv, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk, groupCoordinateCLME_symm_apply]

private theorem leftCoordinateMap_eq_affine {d : ℕ} (a : ℝ × GKEK.Phase d) :
    leftCoordinateMap a = fun x => leftDerivative a x + groupCoordinateCLME d a := by
  funext x
  simp_rw [leftCoordinateMap_eq]
  apply Prod.ext
  · simp [leftDerivative, leftShearA, timeCoordinate, positionInjection,
      LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.add_apply,
      groupCoordinateCLME_apply, add_comm]
  · apply Prod.ext
    · simp [leftDerivative, leftShearA, timeCoordinate, positionInjection,
        LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.add_apply,
        groupCoordinateCLME_apply]
      abel
    · simp [leftDerivative, leftShearA, timeCoordinate, positionInjection,
        LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.add_apply,
        groupCoordinateCLME_apply, add_comm]

private theorem rightCoordinateMap_eq_affine {d : ℕ} (a : ℝ × GKEK.Phase d) :
    rightCoordinateMap a = fun x => rightDerivative a x + groupCoordinateCLME d a := by
  funext x
  simp_rw [rightCoordinateMap_eq]
  ext <;> simp [rightDerivative, rightShearA, momentumCoordinate,
    positionInjection, LinearMap.comp_apply, LinearMap.add_apply,
    groupCoordinateCLME_apply]; ring_nf

private theorem leftCoordinateMap_fderiv {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) :
    (fderiv ℝ (leftCoordinateMap a) x).toLinearMap = leftDerivative a := by
  rw [leftCoordinateMap_eq_affine, fderiv_add_const]
  change (fderiv ℝ (leftDerivative a).toContinuousLinearMap x).toLinearMap = _
  rw [(leftDerivative a).toContinuousLinearMap.fderiv]
  rfl

private theorem rightCoordinateMap_fderiv {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) :
    (fderiv ℝ (rightCoordinateMap a) x).toLinearMap = rightDerivative a := by
  rw [rightCoordinateMap_eq_affine, fderiv_add_const]
  change (fderiv ℝ (rightDerivative a).toContinuousLinearMap x).toLinearMap = _
  rw [(rightDerivative a).toContinuousLinearMap.fderiv]
  rfl

private theorem inverseCoordinateMap_fderiv {d : ℕ} (x : GroupCoordinates d) :
    (fderiv ℝ (inverseCoordinateMap (d := d)) x).toLinearMap =
      -(LinearMap.id : GroupCoordinates d →ₗ[ℝ] GroupCoordinates d) +
        (inverseShearA x).comp inverseShearB := by
  let g : GroupCoordinates d → GKEK.Pos d := fun y => y.1 • y.2.2
  have hg : DifferentiableAt ℝ g x := by fun_prop
  have hq : DifferentiableAt ℝ (positionInjection (d := d)) (g x) :=
    positionInjection.toContinuousLinearMap.differentiableAt
  have hp : DifferentiableAt ℝ (fun y : GroupCoordinates d => y.1) x := by fun_prop
  have hv : DifferentiableAt ℝ (fun y : GroupCoordinates d => y.2.2) x := by fun_prop
  have hpd : fderiv ℝ (fun y : GroupCoordinates d => y.2.2) x =
      momentumCoordinate.toContinuousLinearMap := by
    change fderiv ℝ (momentumCoordinate.toContinuousLinearMap) x = _
    rw [momentumCoordinate.toContinuousLinearMap.fderiv]
  have htd : fderiv ℝ (fun y : GroupCoordinates d => y.1) x =
      timeCoordinate.toContinuousLinearMap := by
    change fderiv ℝ (timeCoordinate.toContinuousLinearMap) x = _
    rw [timeCoordinate.toContinuousLinearMap.fderiv]
  have hprod : fderiv ℝ g x = x.1 • momentumCoordinate.toContinuousLinearMap +
      (timeCoordinate.toContinuousLinearMap).smulRight x.2.2 := by
    change fderiv ℝ ((fun y : GroupCoordinates d => y.1) •
      (fun y : GroupCoordinates d => y.2.2)) x = _
    rw [fderiv_smul hp hv, htd, hpd]
  have hqderiv : fderiv ℝ (positionInjection (d := d)) (g x) =
      positionInjection.toContinuousLinearMap := by
    change fderiv ℝ (positionInjection.toContinuousLinearMap) (g x) = _
    exact positionInjection.toContinuousLinearMap.fderiv
  have hcomp : fderiv ℝ (fun y : GroupCoordinates d => positionInjection (g y)) x =
      positionInjection.toContinuousLinearMap.comp (fderiv ℝ g x) := by
    rw [show (fun y : GroupCoordinates d => positionInjection (g y)) =
      positionInjection ∘ g by rfl, fderiv_comp x hq hg, hqderiv]
  have hlin : DifferentiableAt ℝ (fun y : GroupCoordinates d => -y) x := by fun_prop
  have hsum : DifferentiableAt ℝ (fun y : GroupCoordinates d => -y) x ∧
      DifferentiableAt ℝ (fun y : GroupCoordinates d => positionInjection (g y)) x :=
    ⟨hlin, hq.comp x hg⟩
  have hrepr : inverseCoordinateMap (d := d) =
      fun y => -y + positionInjection (g y) := by
    funext y
    ext <;> simp [inverseCoordinateMap, positionInjection, g]
  have hneg : (fderiv ℝ (fun y : GroupCoordinates d => -y) x).toLinearMap =
      -(LinearMap.id : GroupCoordinates d →ₗ[ℝ] GroupCoordinates d) := by
    rw [show (fun y : GroupCoordinates d => -y) =
      -(fun y : GroupCoordinates d => y) by rfl, fderiv_neg]
    change (-(fderiv ℝ (fun y : GroupCoordinates d => y) x)).toLinearMap = _
    simp
  have hAB : positionInjection.comp
      (x.1 • momentumCoordinate + timeCoordinate.smulRight x.2.2) =
      (inverseShearA x).comp inverseShearB := by
    apply LinearMap.ext
    intro y
    change positionInjection (x.1 • momentumCoordinate y +
      timeCoordinate y • x.2.2) =
      positionInjection (timeCoordinate y • x.2.2 + x.1 • momentumCoordinate y)
    congr 1
    abel
  rw [hrepr]
  change (fderiv ℝ ((fun y : GroupCoordinates d => -y) +
      (fun y => positionInjection (g y))) x).toLinearMap = _
  rw [fderiv_add hsum.1 hsum.2]
  change (fderiv ℝ (fun y : GroupCoordinates d => -y) x).toLinearMap +
      (fderiv ℝ (fun y : GroupCoordinates d => positionInjection (g y)) x).toLinearMap = _
  rw [hneg, hcomp, hprod]
  change -(LinearMap.id : GroupCoordinates d →ₗ[ℝ] GroupCoordinates d) +
      positionInjection.comp (x.1 • momentumCoordinate + timeCoordinate.smulRight x.2.2) = _
  rw [hAB]


private theorem leftCrossZero {d : ℕ} (a : ℝ × GKEK.Phase d) :
    timeCoordinate.comp (leftShearA a) = 0 := by
  apply LinearMap.ext
  intro r
  simp [timeCoordinate, leftShearA, positionInjection, LinearMap.comp_apply]

private theorem rightCrossZero {d : ℕ} (a : ℝ × GKEK.Phase d) :
    momentumCoordinate.comp (rightShearA a) = 0 := by
  ext p
  simp [momentumCoordinate, rightShearA, positionInjection, LinearMap.comp_apply]

private theorem leftCoordinateDet {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) :
    LinearMap.det ((fderiv ℝ (leftCoordinateMap a) x).toLinearMap) = 1 := by
  rw [leftCoordinateMap_fderiv]
  simpa [leftDerivative] using det_id_add_comp_eq_one
    (leftShearA a) timeCoordinate (leftCrossZero a)

private theorem rightCoordinateDet {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) :
    LinearMap.det ((fderiv ℝ (rightCoordinateMap a) x).toLinearMap) = 1 := by
  rw [rightCoordinateMap_fderiv]
  simpa [rightDerivative] using det_id_add_comp_eq_one
    (rightShearA a) momentumCoordinate (rightCrossZero a)

private theorem inverseCrossZero {d : ℕ} (z : GroupCoordinates d) :
    inverseShearB.comp (-(inverseShearA z)) = 0 := by
  apply LinearMap.ext
  intro w
  change (timeCoordinate (-(inverseShearA z) w),
    momentumCoordinate (-(inverseShearA z) w)) = 0
  simp [inverseShearA, timeCoordinate, momentumCoordinate, positionInjection,
    LinearMap.comp_apply]

private theorem inverseCoordinateDetAbs {d : ℕ} (z : GroupCoordinates d) :
    |LinearMap.det ((fderiv ℝ (inverseCoordinateMap (d := d)) z).toLinearMap)| = 1 := by
  rw [inverseCoordinateMap_fderiv]
  have hfactor :
      -(LinearMap.id : GroupCoordinates d →ₗ[ℝ] GroupCoordinates d) +
          (inverseShearA z).comp inverseShearB =
        (-1 : ℝ) • ((LinearMap.id : GroupCoordinates d →ₗ[ℝ] GroupCoordinates d) +
          (-(inverseShearA z)).comp inverseShearB) := by
    apply LinearMap.ext
    intro w
    change -w + inverseShearA z (inverseShearB w) =
      (-1 : ℝ) • (w + (-inverseShearA z) (inverseShearB w))
    simp
  rw [hfactor, LinearMap.det_smul]
  have hdet := det_id_add_comp_eq_one (-(inverseShearA z)) inverseShearB
    (inverseCrossZero z)
  rw [hdet]
  simp

private theorem det_fderiv_conjugate {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃L[ℝ] W) (f : V → V) (x : V) (hf : DifferentiableAt ℝ f x) :
    LinearMap.det ((fderiv ℝ (fun y : W => e (f (e.symm y))) (e x)).toLinearMap) =
      LinearMap.det ((fderiv ℝ f x).toLinearMap) := by
  let ec := e.toContinuousLinearMap
  let es := e.symm.toContinuousLinearMap
  have hs : DifferentiableAt ℝ (fun y : W => es y) (e x) := es.differentiableAt
  have hfx : DifferentiableAt ℝ f (es (e x)) := by simpa [es] using hf
  have hf' : DifferentiableAt ℝ (fun y : W => f (es y)) (e x) :=
    DifferentiableAt.comp (e x) hfx hs
  have hderiv1 : fderiv ℝ (fun y : W => ec (f (es y))) (e x) =
      ec.comp (fderiv ℝ (fun y : W => f (es y)) (e x)) := by
    change fderiv ℝ (ec ∘ (fun y : W => f (es y))) (e x) = _
    rw [fderiv_comp (e x) ec.differentiableAt hf', ec.fderiv]
  have hderiv2 : fderiv ℝ (fun y : W => f (es y)) (e x) =
      (fderiv ℝ f (es (e x))).comp es := by
    change fderiv ℝ (f ∘ (fun y : W => es y)) (e x) = _
    rw [fderiv_comp (e x) (by simpa [es] using hf) hs, es.fderiv]
  have hfc : (fun y : W => e (f (e.symm y))) = (fun y => ec (f (es y))) := by
    funext y
    rfl
  rw [hfc, hderiv1, hderiv2]
  have hfx' : es (e x) = x := by simp [es]
  simp only [hfx']
  change LinearMap.det ((e.toLinearEquiv.toLinearMap).comp
      ((fderiv ℝ f x).toLinearMap.comp e.symm.toLinearEquiv.toLinearMap)) = _
  exact LinearMap.det_conj (fderiv ℝ f x).toLinearMap e.toLinearEquiv

private theorem leftSourceDetAbs {d : ℕ} (a z : ℝ × GKEK.Phase d)
    (hdiff : DifferentiableAt ℝ (fun w => GKEK.kolmogorovMul a w) z) :
    |LinearMap.det ((fderiv ℝ (fun w => GKEK.kolmogorovMul a w) z).toLinearMap)| = 1 := by
  have hdet := det_fderiv_conjugate
    (groupCoordinateCLME d)
    (fun w => GKEK.kolmogorovMul a w) z hdiff
  change LinearMap.det ((fderiv ℝ (leftCoordinateMap a)
    (groupCoordinateCLME d z)).toLinearMap) = _ at hdet
  have hcoord : LinearMap.det
      ((fderiv ℝ (leftCoordinateMap a) (groupCoordinateCLME d z)).toLinearMap) =
      LinearMap.det ((fderiv ℝ (fun w => GKEK.kolmogorovMul a w) z).toLinearMap) := by
    exact hdet
  rw [← hcoord, leftCoordinateDet]
  simp

private theorem rightSourceDetAbs {d : ℕ} (a z : ℝ × GKEK.Phase d)
    (hdiff : DifferentiableAt ℝ (fun w => GKEK.kolmogorovMul w a) z) :
    |LinearMap.det ((fderiv ℝ (fun w => GKEK.kolmogorovMul w a) z).toLinearMap)| = 1 := by
  have hdet := det_fderiv_conjugate
    (groupCoordinateCLME d)
    (fun w => GKEK.kolmogorovMul w a) z hdiff
  change LinearMap.det ((fderiv ℝ (rightCoordinateMap a)
    (groupCoordinateCLME d z)).toLinearMap) = _ at hdet
  have hcoord : LinearMap.det
      ((fderiv ℝ (rightCoordinateMap a) (groupCoordinateCLME d z)).toLinearMap) =
      LinearMap.det ((fderiv ℝ (fun w => GKEK.kolmogorovMul w a) z).toLinearMap) := by
    exact hdet
  rw [← hcoord, rightCoordinateDet]
  simp

private theorem inverseSourceDetAbs {d : ℕ} (z : ℝ × GKEK.Phase d)
    (hdiff : DifferentiableAt ℝ (GKEK.kolmogorovInv (d := d)) z) :
    |LinearMap.det ((fderiv ℝ (GKEK.kolmogorovInv (d := d)) z).toLinearMap)| = 1 := by
  have hdet := det_fderiv_conjugate
    (groupCoordinateCLME d)
    (GKEK.kolmogorovInv (d := d)) z hdiff
  have hcoord : LinearMap.det
      ((fderiv ℝ (inverseCoordinateMap (d := d))
        (groupCoordinateCLME d z)).toLinearMap) =
      LinearMap.det ((fderiv ℝ (GKEK.kolmogorovInv (d := d)) z).toLinearMap) := by
    rw [← inverseCoordinateMap_eq] at hdet
    exact hdet
  rw [← hcoord]
  exact inverseCoordinateDetAbs (groupCoordinateCLME d z)

private def leftCoordinateInverse {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) : GroupCoordinates d :=
  (x.1 - a.1,
    (x.2.1 - a.2.q - (x.1 - a.1) • a.2.p, x.2.2 - a.2.p))

private def rightCoordinateInverse {d : ℕ} (a : ℝ × GKEK.Phase d)
    (x : GroupCoordinates d) : GroupCoordinates d :=
  (x.1 - a.1,
    (x.2.1 - a.2.q - a.1 • (x.2.2 - a.2.p), x.2.2 - a.2.p))

private theorem leftCoordinateMap_leftInverse {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Function.LeftInverse (leftCoordinateInverse a) (leftCoordinateMap a) := by
  intro x
  rw [leftCoordinateMap_eq]
  dsimp [leftCoordinateInverse]
  ext
  all_goals simp [sub_eq_add_neg, add_assoc]

private theorem leftCoordinateMap_rightInverse {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Function.RightInverse (leftCoordinateInverse a) (leftCoordinateMap a) := by
  intro x
  rw [leftCoordinateMap_eq]
  dsimp [leftCoordinateInverse]
  apply Prod.ext
  · simp [sub_eq_add_neg]
  · apply Prod.ext
    · simp [sub_eq_add_neg, add_assoc]
    · simp [sub_eq_add_neg]

private theorem rightCoordinateMap_leftInverse {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Function.LeftInverse (rightCoordinateInverse a) (rightCoordinateMap a) := by
  intro x
  rw [rightCoordinateMap_eq]
  ext <;> simp [rightCoordinateInverse, sub_eq_add_neg, add_assoc, add_comm]

private theorem rightCoordinateMap_rightInverse {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Function.RightInverse (rightCoordinateInverse a) (rightCoordinateMap a) := by
  intro x
  rw [rightCoordinateMap_eq]
  ext <;> simp [rightCoordinateInverse, sub_eq_add_neg, add_assoc, add_comm]

private theorem inverseCoordinateMap_involutive {d : ℕ} :
    Function.Involutive (inverseCoordinateMap (d := d)) := by
  intro x
  ext <;> simp [inverseCoordinateMap]

private theorem leftCoordinateMap_bijective {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Function.Bijective (leftCoordinateMap a) := by
  exact ⟨(leftCoordinateMap_leftInverse a).injective,
    (leftCoordinateMap_rightInverse a).surjective⟩

private theorem rightCoordinateMap_bijective {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Function.Bijective (rightCoordinateMap a) := by
  exact ⟨(rightCoordinateMap_leftInverse a).injective,
    (rightCoordinateMap_rightInverse a).surjective⟩

private theorem inverseCoordinateMap_bijective {d : ℕ} :
    Function.Bijective (inverseCoordinateMap (d := d)) := by
  refine ⟨inverseCoordinateMap_involutive.injective, ?_⟩
  intro y
  exact ⟨inverseCoordinateMap y, inverseCoordinateMap_involutive y⟩

private theorem leftCoordinateMap_conjugate {d : ℕ} (a z : ℝ × GKEK.Phase d) :
    leftCoordinateMap a (groupCoordinateCLME d z) =
      groupCoordinateCLME d (GKEK.kolmogorovMul a z) := by
  simp [leftCoordinateMap, phaseMk_qp]

private theorem rightCoordinateMap_conjugate {d : ℕ} (a z : ℝ × GKEK.Phase d) :
    rightCoordinateMap a (groupCoordinateCLME d z) =
      groupCoordinateCLME d (GKEK.kolmogorovMul z a) := by
  simp [rightCoordinateMap, phaseMk_qp]

private theorem inverseCoordinateMap_conjugate {d : ℕ} (z : ℝ × GKEK.Phase d) :
    inverseCoordinateMap (groupCoordinateCLME d z) =
      groupCoordinateCLME d (GKEK.kolmogorovInv z) := by
  rw [inverseCoordinateMap_eq]
  simp [phaseMk_qp]

private theorem leftTranslationBijective {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Function.Bijective (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) := by
  constructor
  · intro z w h
    apply (groupCoordinateCLME d).injective
    have hc : leftCoordinateMap a (groupCoordinateCLME d z) =
        leftCoordinateMap a (groupCoordinateCLME d w) := by
      rw [leftCoordinateMap_conjugate, leftCoordinateMap_conjugate]
      exact congrArg (groupCoordinateCLME d) h
    exact (leftCoordinateMap_bijective a).1 hc
  · intro z
    obtain ⟨x, hx⟩ := (leftCoordinateMap_bijective a).2 (groupCoordinateCLME d z)
    refine ⟨(groupCoordinateCLME d).symm x, ?_⟩
    apply (groupCoordinateCLME d).injective
    have hc := leftCoordinateMap_conjugate a ((groupCoordinateCLME d).symm x)
    simpa using hc.symm.trans hx

private theorem rightTranslationBijective {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Function.Bijective (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z a) := by
  constructor
  · intro z w h
    apply (groupCoordinateCLME d).injective
    have hc : rightCoordinateMap a (groupCoordinateCLME d z) =
        rightCoordinateMap a (groupCoordinateCLME d w) := by
      rw [rightCoordinateMap_conjugate, rightCoordinateMap_conjugate]
      exact congrArg (groupCoordinateCLME d) h
    exact (rightCoordinateMap_bijective a).1 hc
  · intro z
    obtain ⟨x, hx⟩ := (rightCoordinateMap_bijective a).2 (groupCoordinateCLME d z)
    refine ⟨(groupCoordinateCLME d).symm x, ?_⟩
    apply (groupCoordinateCLME d).injective
    have hc := rightCoordinateMap_conjugate a ((groupCoordinateCLME d).symm x)
    simpa using hc.symm.trans hx

private theorem inversionBijective {d : ℕ} :
    Function.Bijective (GKEK.kolmogorovInv (d := d)) := by
  constructor
  · intro z w h
    apply (groupCoordinateCLME d).injective
    have hc : inverseCoordinateMap (groupCoordinateCLME d z) =
        inverseCoordinateMap (groupCoordinateCLME d w) := by
      rw [inverseCoordinateMap_conjugate, inverseCoordinateMap_conjugate]
      exact congrArg (groupCoordinateCLME d) h
    exact inverseCoordinateMap_bijective.1 hc
  · intro z
    obtain ⟨x, hx⟩ := inverseCoordinateMap_bijective.2 (groupCoordinateCLME d z)
    refine ⟨(groupCoordinateCLME d).symm x, ?_⟩
    apply (groupCoordinateCLME d).injective
    have hc := inverseCoordinateMap_conjugate ((groupCoordinateCLME d).symm x)
    simpa using hc.symm.trans hx

private theorem leftCoordinateMapSmooth {d : ℕ} (a : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (leftCoordinateMap a) := by
  change ContDiff ℝ ∞ (fun x : GroupCoordinates d => leftCoordinateMap a x)
  rw [leftCoordinateMap_eq_affine]
  change ContDiff ℝ ∞ (fun x => (leftDerivative a).toContinuousLinearMap x +
    groupCoordinateCLME d a)
  fun_prop

private theorem rightCoordinateMapSmooth {d : ℕ} (a : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (rightCoordinateMap a) := by
  change ContDiff ℝ ∞ (fun x : GroupCoordinates d => rightCoordinateMap a x)
  rw [rightCoordinateMap_eq_affine]
  change ContDiff ℝ ∞ (fun x => (rightDerivative a).toContinuousLinearMap x +
    groupCoordinateCLME d a)
  fun_prop

private theorem inverseCoordinateMapSmooth {d : ℕ} :
    ContDiff ℝ ∞ (inverseCoordinateMap (d := d)) := by
  change ContDiff ℝ ∞ (fun x : GroupCoordinates d =>
    (-x.1, (-x.2.1 + x.1 • x.2.2, -x.2.2)))
  fun_prop

private theorem inversionSmooth {d : ℕ} :
    ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) := by
  have heq : GKEK.kolmogorovInv (d := d) = fun z =>
      (groupCoordinateCLME d).symm
        (inverseCoordinateMap (groupCoordinateCLME d z)) := by
    funext z
    calc
      GKEK.kolmogorovInv z = (groupCoordinateCLME d).symm
          (groupCoordinateCLME d (GKEK.kolmogorovInv z)) := by simp
      _ = (groupCoordinateCLME d).symm
          (inverseCoordinateMap (groupCoordinateCLME d z)) :=
        congrArg (groupCoordinateCLME d).symm (inverseCoordinateMap_conjugate z).symm
  rw [heq]
  exact (groupCoordinateCLME d).symm.contDiff.comp
    (inverseCoordinateMapSmooth.comp (groupCoordinateCLME d).contDiff)

private theorem leftTranslationSmooth {d : ℕ} (a : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) := by
  have heq : (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) =
      fun z => (groupCoordinateCLME d).symm
        (leftCoordinateMap a (groupCoordinateCLME d z)) := by
    funext z
    calc
      GKEK.kolmogorovMul a z = (groupCoordinateCLME d).symm
          (groupCoordinateCLME d (GKEK.kolmogorovMul a z)) := by simp
      _ = (groupCoordinateCLME d).symm
          (leftCoordinateMap a (groupCoordinateCLME d z)) :=
        congrArg (groupCoordinateCLME d).symm (leftCoordinateMap_conjugate a z).symm
  rw [heq]
  exact (groupCoordinateCLME d).symm.contDiff.comp
    ((leftCoordinateMapSmooth a).comp (groupCoordinateCLME d).contDiff)

private theorem rightTranslationSmooth {d : ℕ} (a : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z a) := by
  have heq : (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z a) =
      fun z => (groupCoordinateCLME d).symm
        (rightCoordinateMap a (groupCoordinateCLME d z)) := by
    funext z
    calc
      GKEK.kolmogorovMul z a = (groupCoordinateCLME d).symm
          (groupCoordinateCLME d (GKEK.kolmogorovMul z a)) := by simp
      _ = (groupCoordinateCLME d).symm
          (rightCoordinateMap a (groupCoordinateCLME d z)) :=
        congrArg (groupCoordinateCLME d).symm (rightCoordinateMap_conjugate a z).symm
  rw [heq]
  exact (groupCoordinateCLME d).symm.contDiff.comp
    ((rightCoordinateMapSmooth a).comp (groupCoordinateCLME d).contDiff)


/-- Theorem the jacobians step in the proof of the invariance of Lebesgue measure and of the kinetic
operators under the group law: left and right group translations and inversion are smooth bijections
whose Jacobian determinants have absolute value one. -/
theorem groupJacobians {d : ℕ} (a : ℝ × GKEK.Phase d) :
    (Function.Bijective (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z)) ∧
    (Function.Bijective (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z a)) ∧
    (Function.Bijective (GKEK.kolmogorovInv (d := d))) ∧
    (ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z)) ∧
    (ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z a)) ∧
    (ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d))) ∧
    (∀ z, |LinearMap.det
      (fderiv ℝ (fun w : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a w) z).toLinearMap| = 1 ∧
      |LinearMap.det
        (fderiv ℝ (fun w : ℝ × GKEK.Phase d => GKEK.kolmogorovMul w a) z).toLinearMap| = 1 ∧
      |LinearMap.det
        (fderiv ℝ (GKEK.kolmogorovInv (d := d)) z).toLinearMap| = 1) := by
  refine ⟨leftTranslationBijective a, rightTranslationBijective a, inversionBijective,
    leftTranslationSmooth a, rightTranslationSmooth a, inversionSmooth, ?_⟩
  intro z
  have hleft : DifferentiableAt ℝ (fun w : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul a w) z :=
    ((leftTranslationSmooth a).differentiable (by simp)).differentiableAt
  have hright : DifferentiableAt ℝ (fun w : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul w a) z :=
    ((rightTranslationSmooth a).differentiable (by simp)).differentiableAt
  have hinv : DifferentiableAt ℝ (GKEK.kolmogorovInv (d := d)) z :=
    (inversionSmooth.differentiable (by simp)).differentiableAt
  exact ⟨leftSourceDetAbs a z hleft, rightSourceDetAbs a z hright,
    inverseSourceDetAbs z hinv⟩

end GKEK.Internal.Regularity

end
