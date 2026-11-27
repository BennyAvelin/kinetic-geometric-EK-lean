/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrKNorms

/-! # Derivative kernel bounds -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

private lemma gradientCoordinate_eq_fderiv {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left

private def phasePairLinear {d : ℕ} (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem phasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    phasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private def phaseQInjection {d : ℕ} : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  phasePairLinear (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d) 0

private def phasePInjection {d : ℕ} : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  phasePairLinear 0 (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d)

private theorem phase_mk_add {d : ℕ} (x₁ x₂ y₁ y₂ : GKEK.Pos d) :
    GKEK.Phase.mk (x₁ + x₂) (y₁ + y₂) =
      GKEK.Phase.mk x₁ y₁ + GKEK.Phase.mk x₂ y₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem phase_mk_qp {d : ℕ} (y : GKEK.Phase d) :
    GKEK.Phase.mk y.q y.p = y := by
  change WithLp.toLp 2 (WithLp.ofLp y) = y
  exact WithLp.toLp_ofLp 2 y

private theorem phaseQInjection_add {d : ℕ} (x p : GKEK.Pos d) :
    phaseQInjection x + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p := by
  change GKEK.Phase.mk x 0 + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p
  rw [← phase_mk_add]
  simp

private theorem phasePInjection_add {d : ℕ} (q p : GKEK.Pos d) :
    phasePInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  change GKEK.Phase.mk 0 p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p
  rw [← phase_mk_add]
  simp

private theorem fderiv_affine_comp_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun u => g (L u + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun u : E => L u + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun u : E => g (L u + a)) = g ∘ (fun u => L u + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem qSlice_fderiv_eq {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : GKEK.Phase d → F)
    (q p v : GKEK.Pos d) (hf : DifferentiableAt ℝ f (GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => f (GKEK.Phase.mk x p)) q v =
      fderiv ℝ f (GKEK.Phase.mk q p) (GKEK.Phase.mk v 0) := by
  let a : GKEK.Phase d := GKEK.Phase.mk 0 p
  have hpoint : phaseQInjection q + a = GKEK.Phase.mk q p := by
    simpa [a] using phaseQInjection_add q p
  have hfun : (fun x : GKEK.Pos d => f (GKEK.Phase.mk x p)) =
      fun x => f (phaseQInjection x + a) := by
    funext x
    rw [phaseQInjection_add]
  rw [hfun]
  have hf' : DifferentiableAt ℝ f (phaseQInjection q + a) := by
    rw [hpoint]
    exact hf
  rw [fderiv_affine_comp_apply f phaseQInjection a q v hf', hpoint]
  change fderiv ℝ f (GKEK.Phase.mk q p) (phaseQInjection v) = _
  simp [phaseQInjection, phasePairLinear_apply]

private theorem pSlice_fderiv_eq {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : GKEK.Phase d → F)
    (q p v : GKEK.Pos d) (hf : DifferentiableAt ℝ f (GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => f (GKEK.Phase.mk q x)) p v =
      fderiv ℝ f (GKEK.Phase.mk q p) (GKEK.Phase.mk 0 v) := by
  let a : GKEK.Phase d := GKEK.Phase.mk q 0
  have hpoint : phasePInjection p + a = GKEK.Phase.mk q p := by
    simpa [a] using phasePInjection_add q p
  have hfun : (fun x : GKEK.Pos d => f (GKEK.Phase.mk q x)) =
      fun x => f (phasePInjection x + a) := by
    funext x
    rw [phasePInjection_add]
  rw [hfun]
  have hf' : DifferentiableAt ℝ f (phasePInjection p + a) := by
    rw [hpoint]
    exact hf
  rw [fderiv_affine_comp_apply f phasePInjection a p v hf', hpoint]
  change fderiv ℝ f (GKEK.Phase.mk q p) (phasePInjection v) = _
  simp [phasePInjection, phasePairLinear_apply]

private theorem gradientQ_coordinate_eq_phaseFDeriv {d : ℕ} (t : ℝ)
    (ht : 0 < t) (q p : GKEK.Pos d) (j : Fin d) :
    GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk q p) j =
      fderiv ℝ (fun y : GKEK.Phase d => retardedKernel t y)
        (GKEK.Phase.mk q p) (GKEK.Phase.mk (EuclideanSpace.single j 1) 0) := by
  unfold GKEK.gradQ
  rw [gradientCoordinate_eq_fderiv]
  exact qSlice_fderiv_eq _ q p (EuclideanSpace.single j 1)
    ((kernelSmooth (d := d) (t := t) ht).contDiffAt.differentiableAt (by norm_num))

private theorem gradientP_coordinate_eq_phaseFDeriv {d : ℕ} (t : ℝ)
    (ht : 0 < t) (q p : GKEK.Pos d) (j : Fin d) :
    GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk q p) j =
      fderiv ℝ (fun y : GKEK.Phase d => retardedKernel t y)
        (GKEK.Phase.mk q p) (GKEK.Phase.mk 0 (EuclideanSpace.single j 1)) := by
  unfold GKEK.gradP
  rw [gradientCoordinate_eq_fderiv]
  exact pSlice_fderiv_eq _ q p (EuclideanSpace.single j 1)
    ((kernelSmooth (d := d) (t := t) ht).contDiffAt.differentiableAt (by norm_num))

private theorem qSecondFDeriv_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x u v : E) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u =
      iteratedFDeriv ℝ 2 f x ![u, v] := by
  have hfd : DifferentiableAt ℝ (fun y => fderiv ℝ f y) x := by
    have hcont : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y) x := by
      let Ffam : E → E → ℝ := fun _ y => f y
      have hunc : ContDiffAt ℝ 2 (Function.uncurry Ffam) (x, x) := by
        change ContDiffAt ℝ 2 (f ∘ fun y : E × E => y.2) (x, x)
        exact hf.comp (x, x) (by fun_prop)
      have hid : ContDiffAt ℝ 1 (fun y : E => y) x := contDiff_id.contDiffAt
      have h := ContDiffAt.fderiv hunc hid (by norm_num)
      change ContDiffAt ℝ 1 (fun y : E => fderiv ℝ f y) x at h
      exact h
    exact hcont.differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply hfd (differentiableAt_const v)]
  simp

private theorem fderiv_constDir_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (x v : E)
    (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (fun y => fderiv ℝ f y v) x := by
  let Ffam : E → E → ℝ := fun _ y => f y
  have hunc : ContDiffAt ℝ 2 (Function.uncurry Ffam) (x, x) := by
    change ContDiffAt ℝ 2 (f ∘ fun z : E × E => z.2) (x, x)
    exact hf.comp (x, x) (by fun_prop)
  have hid : ContDiffAt ℝ 1 (fun y : E => y) x := contDiff_id.contDiffAt
  have h := ContDiffAt.fderiv hunc hid (by norm_num)
  change ContDiffAt ℝ 1 (fun y => fderiv ℝ f y) x at h
  have hEval := ContDiffAt.continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ (E' := E) (Fₗ' := ℝ) v) h
  change ContDiffAt ℝ 1 (fun y => fderiv ℝ f y v) x at hEval
  exact hEval

private theorem gradientQ_component_contDiffAt {d : ℕ} (t : ℝ) (ht : 0 < t)
    (q p : GKEK.Pos d) (j : Fin d) :
    ContDiffAt ℝ 1
      (fun x : GKEK.Pos d =>
        GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p) j) q := by
  let f : GKEK.Phase d → ℝ := fun y => retardedKernel t y
  let v : GKEK.Phase d := GKEK.Phase.mk (EuclideanSpace.single j 1) 0
  have hf : ContDiffAt ℝ 2 f (GKEK.Phase.mk q p) := by
    exact (kernelSmooth (d := d) (t := t) ht).contDiffAt.of_le (by norm_num)
  have hg := fderiv_constDir_contDiffAt f (GKEK.Phase.mk q p) v hf
  let a : GKEK.Phase d := GKEK.Phase.mk 0 p
  have hg' : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y v)
      (phaseQInjection q + a) := by
    rw [phaseQInjection_add]
    exact hg
  have hmap : ContDiffAt ℝ 1 (fun x : GKEK.Pos d => phaseQInjection x + a) q := by
    fun_prop
  have hcomp := hg'.comp q hmap
  have hphase : (fun x : GKEK.Pos d => GKEK.Phase.mk x p) =
      fun x => phaseQInjection x + a := by
    funext x
    exact (phaseQInjection_add x p).symm
  have hgrad : (fun x : GKEK.Pos d =>
      GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p) j) =
      fun x => fderiv ℝ f (GKEK.Phase.mk x p) v := by
    funext x
    exact gradientQ_coordinate_eq_phaseFDeriv t ht x p j
  rw [hgrad]
  simpa only [Function.comp_def, ← hphase] using hcomp

private theorem gradientP_component_contDiffAt {d : ℕ} (t : ℝ) (ht : 0 < t)
    (q p : GKEK.Pos d) (j : Fin d) :
    ContDiffAt ℝ 1
      (fun x : GKEK.Pos d =>
        GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p) j) q := by
  let f : GKEK.Phase d → ℝ := fun y => retardedKernel t y
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single j 1)
  have hf : ContDiffAt ℝ 2 f (GKEK.Phase.mk q p) := by
    exact (kernelSmooth (d := d) (t := t) ht).contDiffAt.of_le (by norm_num)
  have hg := fderiv_constDir_contDiffAt f (GKEK.Phase.mk q p) v hf
  let a : GKEK.Phase d := GKEK.Phase.mk 0 p
  have hg' : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y v)
      (phaseQInjection q + a) := by
    rw [phaseQInjection_add]
    exact hg
  have hmap : ContDiffAt ℝ 1 (fun x : GKEK.Pos d => phaseQInjection x + a) q := by
    fun_prop
  have hcomp := hg'.comp q hmap
  have hphase : (fun x : GKEK.Pos d => GKEK.Phase.mk x p) =
      fun x => phaseQInjection x + a := by
    funext x
    exact (phaseQInjection_add x p).symm
  have hgrad : (fun x : GKEK.Pos d =>
      GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p) j) =
      fun x => fderiv ℝ f (GKEK.Phase.mk x p) v := by
    funext x
    exact gradientP_coordinate_eq_phaseFDeriv t ht x p j
  rw [hgrad]
  simpa only [Function.comp_def, ← hphase] using hcomp

private theorem qGradientSlice_differentiableAt {d : ℕ} (t : ℝ) (ht : 0 < t)
    (q p : GKEK.Pos d) :
    DifferentiableAt ℝ
      (fun x : GKEK.Pos d =>
        GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p)) q := by
  apply (differentiableAt_piLp 2).mpr
  intro j
  simpa using
    (gradientQ_component_contDiffAt t ht q p j).differentiableAt (by norm_num)

private theorem pGradientSlice_differentiableAt {d : ℕ} (t : ℝ) (ht : 0 < t)
    (q p : GKEK.Pos d) :
    DifferentiableAt ℝ
      (fun x : GKEK.Pos d =>
        GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p)) q := by
  apply (differentiableAt_piLp 2).mpr
  intro j
  simpa using
    (gradientP_component_contDiffAt t ht q p j).differentiableAt (by norm_num)

private theorem gradientQ_xDerivative_component {d : ℕ} (t : ℝ) (ht : 0 < t)
    (q p : GKEK.Pos d) (i j : Fin d) :
    fderiv ℝ (fun x : GKEK.Pos d =>
      GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p) j)
      q (EuclideanSpace.single i 1) =
      iteratedFDeriv ℝ 2 (fun y : GKEK.Phase d => retardedKernel t y)
        (GKEK.Phase.mk q p)
        ![GKEK.Phase.mk (EuclideanSpace.single i 1) 0,
          GKEK.Phase.mk (EuclideanSpace.single j 1) 0] := by
  let f : GKEK.Phase d → ℝ := fun y => retardedKernel t y
  let v : GKEK.Phase d := GKEK.Phase.mk (EuclideanSpace.single j 1) 0
  let u : GKEK.Phase d := GKEK.Phase.mk (EuclideanSpace.single i 1) 0
  have hf : ContDiffAt ℝ 2 f (GKEK.Phase.mk q p) :=
    (kernelSmooth (d := d) (t := t) ht).contDiffAt.of_le (by norm_num)
  have hg : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) (GKEK.Phase.mk q p) :=
    (fderiv_constDir_contDiffAt f (GKEK.Phase.mk q p) v hf).differentiableAt (by norm_num)
  have hfun : (fun x : GKEK.Pos d =>
      GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p) j) =
      fun x => fderiv ℝ f (GKEK.Phase.mk x p) v := by
    funext x
    exact gradientQ_coordinate_eq_phaseFDeriv t ht x p j
  rw [hfun, qSlice_fderiv_eq (fun y => fderiv ℝ f y v) q p
    (EuclideanSpace.single i 1) hg]
  exact qSecondFDeriv_at f (GKEK.Phase.mk q p) u v hf

private theorem gradientP_xDerivative_component {d : ℕ} (t : ℝ) (ht : 0 < t)
    (q p : GKEK.Pos d) (i j : Fin d) :
    fderiv ℝ (fun x : GKEK.Pos d =>
      GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p) j)
      q (EuclideanSpace.single i 1) =
      iteratedFDeriv ℝ 2 (fun y : GKEK.Phase d => retardedKernel t y)
        (GKEK.Phase.mk q p)
        ![GKEK.Phase.mk (EuclideanSpace.single i 1) 0,
          GKEK.Phase.mk 0 (EuclideanSpace.single j 1)] := by
  let f : GKEK.Phase d → ℝ := fun y => retardedKernel t y
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single j 1)
  let u : GKEK.Phase d := GKEK.Phase.mk (EuclideanSpace.single i 1) 0
  have hf : ContDiffAt ℝ 2 f (GKEK.Phase.mk q p) :=
    (kernelSmooth (d := d) (t := t) ht).contDiffAt.of_le (by norm_num)
  have hg : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) (GKEK.Phase.mk q p) :=
    (fderiv_constDir_contDiffAt f (GKEK.Phase.mk q p) v hf).differentiableAt (by norm_num)
  have hfun : (fun x : GKEK.Pos d =>
      GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p) j) =
      fun x => fderiv ℝ f (GKEK.Phase.mk x p) v := by
    funext x
    exact gradientP_coordinate_eq_phaseFDeriv t ht x p j
  rw [hfun, qSlice_fderiv_eq (fun y => fderiv ℝ f y v) q p
    (EuclideanSpace.single i 1) hg]
  exact qSecondFDeriv_at f (GKEK.Phase.mk q p) u v hf

private noncomputable def kernelDerivativeField {d : ℕ} : ℝ × GKEK.Phase d → GKEK.Pos d :=
  fun z => z.1 • GKEK.gradQ (fun w => retardedKernel w.1 w.2) z +
    GKEK.gradP (fun w => retardedKernel w.1 w.2) z

private theorem derivativeField_xDerivative_component {d : ℕ} (t : ℝ) (ht : 0 < t)
    (q p : GKEK.Pos d) (i j : Fin d) :
    (fderiv ℝ (fun x : GKEK.Pos d =>
      kernelDerivativeField (t, GKEK.Phase.mk x p)) q)
      (EuclideanSpace.single i 1) j =
      t * iteratedFDeriv ℝ 2 (fun y : GKEK.Phase d => retardedKernel t y)
        (GKEK.Phase.mk q p)
        ![GKEK.Phase.mk (EuclideanSpace.single i 1) 0,
          GKEK.Phase.mk (EuclideanSpace.single j 1) 0] +
      iteratedFDeriv ℝ 2 (fun y : GKEK.Phase d => retardedKernel t y)
        (GKEK.Phase.mk q p)
        ![GKEK.Phase.mk (EuclideanSpace.single i 1) 0,
          GKEK.Phase.mk 0 (EuclideanSpace.single j 1)] := by
  let Q : GKEK.Pos d → GKEK.Pos d := fun x =>
    GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p)
  let P : GKEK.Pos d → GKEK.Pos d := fun x =>
    GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, GKEK.Phase.mk x p)
  have hQ : DifferentiableAt ℝ Q q := qGradientSlice_differentiableAt t ht q p
  have hP : DifferentiableAt ℝ P q := pGradientSlice_differentiableAt t ht q p
  have hlin : fderiv ℝ (fun x => t • Q x + P x) q =
      t • fderiv ℝ Q q + fderiv ℝ P q := by
    calc
      fderiv ℝ (fun x => t • Q x + P x) q =
          fderiv ℝ ((fun x => t • Q x) + P) q := rfl
      _ = fderiv ℝ (fun x => t • Q x) q + fderiv ℝ P q :=
        fderiv_add (hQ.const_smul t) hP
      _ = t • fderiv ℝ Q q + fderiv ℝ P q := by
        rw [fderiv_fun_const_smul hQ t]
  change (fderiv ℝ (fun x => t • Q x + P x) q)
      (EuclideanSpace.single i 1) j = _
  rw [hlin]
  have hQcomp : (fderiv ℝ Q q (EuclideanSpace.single i 1)) j =
      fderiv ℝ (fun x => Q x j) q (EuclideanSpace.single i 1) := by
    let e : GKEK.Pos d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) j
    have houter : DifferentiableAt ℝ (fun x : GKEK.Pos d => e x) (Q q) :=
      e.differentiableAt
    have hcomp : fderiv ℝ (fun x => Q x j) q = e.comp (fderiv ℝ Q q) := by
      change fderiv ℝ ((fun x => e x) ∘ Q) q = e.comp (fderiv ℝ Q q)
      have hderOuter : fderiv ℝ (fun x : GKEK.Pos d => e x) (Q q) = e :=
        e.fderiv
      rw [fderiv_comp q houter hQ]
      rw [hderOuter]
    simpa [e] using
      (congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hcomp).symm
  have hPcomp : (fderiv ℝ P q (EuclideanSpace.single i 1)) j =
      fderiv ℝ (fun x => P x j) q (EuclideanSpace.single i 1) := by
    let e : GKEK.Pos d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) j
    have houter : DifferentiableAt ℝ (fun x : GKEK.Pos d => e x) (P q) :=
      e.differentiableAt
    have hcomp : fderiv ℝ (fun x => P x j) q = e.comp (fderiv ℝ P q) := by
      change fderiv ℝ ((fun x => e x) ∘ P) q = e.comp (fderiv ℝ P q)
      have hderOuter : fderiv ℝ (fun x : GKEK.Pos d => e x) (P q) = e :=
        e.fderiv
      rw [fderiv_comp q houter hP]
      rw [hderOuter]
    simpa [e] using
      (congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hcomp).symm
  change t * ((fderiv ℝ Q q (EuclideanSpace.single i 1)).ofLp j) +
      ((fderiv ℝ P q (EuclideanSpace.single i 1)).ofLp j) = _
  rw [hQcomp, hPcomp]
  rw [gradientQ_xDerivative_component t ht q p i j,
    gradientP_xDerivative_component t ht q p i j]

private theorem euclidean_coordinate_abs_le_norm {d : ℕ} (x : GKEK.Pos d) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  calc
    |x i| = |inner ℝ x (EuclideanSpace.single i 1)| := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ ≤ ‖x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := abs_real_inner_le_norm _ _
    _ = ‖x‖ := by simp

private theorem euclidean_norm_le_sum_abs {d : ℕ} (x : GKEK.Pos d) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  have hx : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
  calc
    ‖x‖ = ‖∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← hx]
    _ ≤ ∑ i : Fin d, ‖x i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |x i| := by simp [norm_smul]

private theorem scalarOperator_norm_le_sum {d : ℕ}
    (L : GKEK.Pos d →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin d, |L (EuclideanSpace.single i (1 : ℝ))| := by
  let M : ℝ := ∑ i : Fin d, |L (EuclideanSpace.single i (1 : ℝ))|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply ContinuousLinearMap.opNorm_le_bound L hM
  intro x
  have hx : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
  have hLx : L x = ∑ i : Fin d, x i * L (EuclideanSpace.single i (1 : ℝ)) := by
    calc
      L x = L (∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ)) :=
        congrArg L hx
      _ = ∑ i : Fin d, L (x i • EuclideanSpace.single i (1 : ℝ)) := map_sum _ _ _
      _ = ∑ i : Fin d, x i * L (EuclideanSpace.single i (1 : ℝ)) := by simp
  calc
    ‖L x‖ = ‖∑ i : Fin d, x i * L (EuclideanSpace.single i (1 : ℝ))‖ := by rw [hLx]
    _ ≤ ∑ i : Fin d, |x i| * |L (EuclideanSpace.single i (1 : ℝ))| := by
      calc
        ‖∑ i : Fin d, x i * L (EuclideanSpace.single i (1 : ℝ))‖ =
            |∑ i : Fin d, x i * L (EuclideanSpace.single i (1 : ℝ))| := by simp
        _ ≤ ∑ i : Fin d, |x i * L (EuclideanSpace.single i (1 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |x i| * |L (EuclideanSpace.single i (1 : ℝ))| := by simp [abs_mul]
    _ ≤ ‖x‖ * M := by
      calc
        (∑ i : Fin d, |x i| * |L (EuclideanSpace.single i (1 : ℝ))|) ≤
            ∑ i : Fin d, ‖x‖ * |L (EuclideanSpace.single i (1 : ℝ))| := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (euclidean_coordinate_abs_le_norm x i) (abs_nonneg _)
        _ = ‖x‖ * ∑ i : Fin d, |L (EuclideanSpace.single i (1 : ℝ))| := by
          rw [Finset.mul_sum]
        _ = ‖x‖ * M := rfl
    _ = M * ‖x‖ := by dsimp [M]; ring

private theorem operator_norm_le_double_sum {d : ℕ}
    (T : GKEK.Pos d →L[ℝ] GKEK.Pos d) :
    ‖T‖ ≤ ∑ i : Fin d, ∑ j : Fin d,
      |(T (EuclideanSpace.single i (1 : ℝ))) j| := by
  let M : ℝ := ∑ i : Fin d, ∑ j : Fin d,
    |(T (EuclideanSpace.single i (1 : ℝ))) j|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply ContinuousLinearMap.opNorm_le_bound T hM
  intro x
  have hx : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
  have hTx : T x = ∑ i : Fin d, x i • T (EuclideanSpace.single i (1 : ℝ)) := by
    calc
      T x = T (∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ)) :=
        congrArg T hx
      _ = ∑ i : Fin d, T (x i • EuclideanSpace.single i (1 : ℝ)) := map_sum _ _ _
      _ = ∑ i : Fin d, x i • T (EuclideanSpace.single i (1 : ℝ)) := by simp
  calc
    ‖T x‖ ≤ ∑ j : Fin d, |(T x) j| := euclidean_norm_le_sum_abs (T x)
    _ = ∑ j : Fin d, |∑ i : Fin d,
        x i * (T (EuclideanSpace.single i (1 : ℝ))) j| := by
      apply Finset.sum_congr rfl
      intro j hj
      change |(T x).ofLp j| =
        |∑ i : Fin d, x i * (T (EuclideanSpace.single i (1 : ℝ))).ofLp j|
      rw [hTx]
      simp [WithLp.ofLp_smul, WithLp.ofLp_sum]
    _ ≤ ∑ j : Fin d, ∑ i : Fin d,
        |x i| * |(T (EuclideanSpace.single i (1 : ℝ))) j| := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        |∑ i : Fin d, x i * (T (EuclideanSpace.single i (1 : ℝ))) j| ≤
            ∑ i : Fin d, |x i * (T (EuclideanSpace.single i (1 : ℝ))) j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |x i| * |(T (EuclideanSpace.single i (1 : ℝ))) j| := by
          simp [abs_mul]
    _ ≤ ‖x‖ * M := by
      calc
        (∑ j : Fin d, ∑ i : Fin d,
            |x i| * |(T (EuclideanSpace.single i (1 : ℝ))) j|) ≤
          ∑ j : Fin d, ∑ i : Fin d,
            ‖x‖ * |(T (EuclideanSpace.single i (1 : ℝ))) j| := by
          apply Finset.sum_le_sum
          intro j hj
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (euclidean_coordinate_abs_le_norm x i) (abs_nonneg _)
        _ = ‖x‖ * ∑ i : Fin d, ∑ j : Fin d,
            |(T (EuclideanSpace.single i (1 : ℝ))) j| := by
          rw [Finset.sum_comm]
          calc
            (∑ i : Fin d, ∑ j : Fin d,
                ‖x‖ * |(T (EuclideanSpace.single i (1 : ℝ))) j|) =
              ∑ i : Fin d, ‖x‖ * ∑ j : Fin d,
                |(T (EuclideanSpace.single i (1 : ℝ))) j| := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.mul_sum]
            _ = ‖x‖ * ∑ i : Fin d, ∑ j : Fin d,
                |(T (EuclideanSpace.single i (1 : ℝ))) j| := by rw [Finset.mul_sum]
        _ = ‖x‖ * M := rfl
    _ = M * ‖x‖ := by dsimp [M]; ring

private noncomputable def directionalKernelDerivative {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) (t : ℝ) (y : GKEK.Phase d) : ℝ :=
  iteratedFDeriv ℝ n (fun w : GKEK.Phase d => retardedKernel t w) y
    (fun i => if isX i then
      GKEK.Phase.mk (EuclideanSpace.single (ix i) (1 : ℝ)) 0
      else GKEK.Phase.mk 0 (EuclideanSpace.single (ix i) (1 : ℝ)))

private noncomputable def directionalNormConstant {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) (q : ℝ) (hq : 1 ≤ q) : ℝ :=
  Classical.choose (kernelDerivativeNormScaling (d := d) n ix isX q hq)

private theorem directionalNormConstant_nonneg {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) (q : ℝ) (hq : 1 ≤ q) :
    0 ≤ directionalNormConstant ix isX q hq := by
  exact (Classical.choose_spec
    (kernelDerivativeNormScaling (d := d) n ix isX q hq)).1

private theorem directionalNormConstant_scaling {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) (q : ℝ) (hq : 1 ≤ q)
    (t : ℝ) (ht : 0 < t) :
    let dxCount : ℝ := (Finset.univ.filter (fun i : Fin n => isX i = true)).card
    let dvCount : ℝ := (n : ℝ) - dxCount
    (eLpNorm (fun y : GKEK.Phase d => |directionalKernelDerivative ix isX t y|)
      (ENNReal.ofReal q) volume < ⊤) ∧
    (eLpNorm (fun y : GKEK.Phase d => |directionalKernelDerivative ix isX t y|)
      (ENNReal.ofReal q) volume).toReal =
      directionalNormConstant ix isX q hq *
        Real.rpow t (-(3 / 2 * dxCount + 1 / 2 * dvCount +
          2 * (d : ℝ) * (1 - 1 / q))) := by
  have h := (Classical.choose_spec
    (kernelDerivativeNormScaling (d := d) n ix isX q hq)).2 t ht
  simpa [directionalKernelDerivative, directionalNormConstant] using h

private theorem directionalKernelDerivative_continuous {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) (t : ℝ) (ht : 0 < t) :
    Continuous (directionalKernelDerivative ix isX t) := by
  have hcontIter : Continuous
      (fun y : GKEK.Phase d =>
        iteratedFDeriv ℝ n (fun w : GKEK.Phase d => retardedKernel t w) y) :=
    (kernelSmooth (d := d) (t := t) ht).continuous_iteratedFDeriv
      (by simp : n ≤ (∞ : ℕ∞ω))
  have hcontD : Continuous (fun y : GKEK.Phase d =>
      (iteratedFDeriv ℝ n (fun w : GKEK.Phase d => retardedKernel t w) y)
        (fun i => if isX i then
          GKEK.Phase.mk (EuclideanSpace.single (ix i) 1) 0
          else GKEK.Phase.mk 0 (EuclideanSpace.single (ix i) 1))) :=
    ContinuousEval.continuous_eval.comp
      (hcontIter.prodMk (continuous_const : Continuous fun _ : GKEK.Phase d =>
        fun i => if isX i then
          GKEK.Phase.mk (EuclideanSpace.single (ix i) 1) 0
          else GKEK.Phase.mk 0 (EuclideanSpace.single (ix i) 1)))
  change Continuous (fun y : GKEK.Phase d =>
    iteratedFDeriv ℝ n (fun w : GKEK.Phase d => retardedKernel t w) y
      (fun i => if isX i = true then
        GKEK.Phase.mk (EuclideanSpace.single (ix i) 1) 0
        else GKEK.Phase.mk 0 (EuclideanSpace.single (ix i) 1)))
  exact hcontD

private theorem eLpNorm_scalar_mul_const_le {α F : Type*}
    [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → ℝ) (v : F) (p : ENNReal) (μ : Measure α)
    (hf : AEStronglyMeasurable f μ) (hv : ‖v‖ ≤ 1) :
    eLpNorm (fun x => f x • v) p μ ≤ eLpNorm f p μ := by
  have hbound : ∀ᵐ x ∂μ, ‖f x • v‖ₑ ≤ (1 : NNReal) * ‖f x‖ₑ := by
    filter_upwards with x
    rw [ENNReal.coe_one, one_mul]
    calc
      ‖f x • v‖ₑ = (‖f x • v‖₊ : ENNReal) := eNorm_eq_nnNorm _
      _ ≤ (‖f x‖₊ : ENNReal) := ENNReal.coe_le_coe.mpr (by
        have hn : ‖f x • v‖ ≤ ‖f x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) hv
        exact_mod_cast hn)
      _ = ‖f x‖ₑ := (eNorm_eq_nnNorm _).symm
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
    (f := fun x => f x • v) (g := f) (c := 1) (hf.smul_const v)
    (p := p) hbound
  simpa using h

private theorem directional_signed_eLpNorm_eq_abs {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) (t : ℝ) (ht : 0 < t)
    (q : ℝ) :
    eLpNorm (directionalKernelDerivative ix isX t) (ENNReal.ofReal q) volume =
      eLpNorm (fun y => |directionalKernelDerivative ix isX t y|)
        (ENNReal.ofReal q) volume := by
  have hcont := directionalKernelDerivative_continuous ix isX t ht
  simpa only [Real.norm_eq_abs] using
    (eLpNorm_norm (directionalKernelDerivative ix isX t) hcont.aestronglyMeasurable).symm

private theorem directional_signed_eLpNorm_scaling {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) (t : ℝ) (ht : 0 < t)
    (q : ℝ) (hq : 1 ≤ q) :
    (eLpNorm (directionalKernelDerivative ix isX t) (ENNReal.ofReal q) volume < ⊤) ∧
    (eLpNorm (directionalKernelDerivative ix isX t) (ENNReal.ofReal q) volume).toReal =
      directionalNormConstant ix isX q hq *
        Real.rpow t (-(3 / 2 *
            ((Finset.univ.filter (fun i : Fin n => isX i = true)).card : ℝ) +
          1 / 2 * ((n : ℝ) -
            ((Finset.univ.filter (fun i : Fin n => isX i = true)).card : ℝ)) +
            2 * (d : ℝ) * (1 - 1 / q))) := by
  rw [directional_signed_eLpNorm_eq_abs ix isX t ht q]
  exact directionalNormConstant_scaling ix isX q hq t ht

private theorem directional_signed_eLpNorm_eq_ofReal {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) (t : ℝ) (ht : 0 < t)
    (q : ℝ) (hq : 1 ≤ q) :
    eLpNorm (directionalKernelDerivative ix isX t) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (directionalNormConstant ix isX q hq *
        Real.rpow t (-(3 / 2 *
            ((Finset.univ.filter (fun i : Fin n => isX i = true)).card : ℝ) +
          1 / 2 * ((n : ℝ) -
            ((Finset.univ.filter (fun i : Fin n => isX i = true)).card : ℝ)) +
          2 * (d : ℝ) * (1 - 1 / q)))) := by
  obtain ⟨hfinite, hscale⟩ :=
    directional_signed_eLpNorm_scaling ix isX t ht q hq
  calc
    eLpNorm (directionalKernelDerivative ix isX t) (ENNReal.ofReal q) volume =
        ENNReal.ofReal
          (eLpNorm (directionalKernelDerivative ix isX t) (ENNReal.ofReal q) volume).toReal :=
      (ENNReal.ofReal_toReal hfinite.ne).symm
    _ = _ := by rw [hscale]

private noncomputable def qKernelDerivative {d : ℕ} (i : Fin d) :
    ℝ → GKEK.Phase d → ℝ := fun t y =>
  directionalKernelDerivative (fun _ : Fin 1 => i) (fun _ => true) t y

private noncomputable def pKernelDerivative {d : ℕ} (i : Fin d) :
    ℝ → GKEK.Phase d → ℝ := fun t y =>
  directionalKernelDerivative (fun _ : Fin 1 => i) (fun _ => false) t y

private noncomputable def qqKernelDerivative {d : ℕ} (i j : Fin d) :
    ℝ → GKEK.Phase d → ℝ := fun t y =>
  directionalKernelDerivative ![i, j] ![true, true] t y

private noncomputable def qpKernelDerivative {d : ℕ} (i j : Fin d) :
    ℝ → GKEK.Phase d → ℝ := fun t y =>
  directionalKernelDerivative ![i, j] ![true, false] t y

private theorem qKernelDerivative_scaling {d : ℕ} (i : Fin d) (q : ℝ)
    (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    eLpNorm (fun y => |qKernelDerivative i t y|) (ENNReal.ofReal q) volume < ⊤ ∧
    (eLpNorm (fun y => |qKernelDerivative i t y|) (ENNReal.ofReal q) volume).toReal =
      directionalNormConstant (fun _ : Fin 1 => i) (fun _ => true) q hq *
        Real.rpow t (-(3 / 2 + 2 * (d : ℝ) * (1 - 1 / q))) := by
  have h := directionalNormConstant_scaling
    (fun _ : Fin 1 => i) (fun _ => true) q hq t ht
  simpa [qKernelDerivative] using h

private theorem pKernelDerivative_scaling {d : ℕ} (i : Fin d) (q : ℝ)
    (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    eLpNorm (fun y => |pKernelDerivative i t y|) (ENNReal.ofReal q) volume < ⊤ ∧
    (eLpNorm (fun y => |pKernelDerivative i t y|) (ENNReal.ofReal q) volume).toReal =
      directionalNormConstant (fun _ : Fin 1 => i) (fun _ => false) q hq *
        Real.rpow t (-(1 / 2 + 2 * (d : ℝ) * (1 - 1 / q))) := by
  have h := directionalNormConstant_scaling
    (fun _ : Fin 1 => i) (fun _ => false) q hq t ht
  simpa [pKernelDerivative] using h

private theorem qKernelDerivative_eLpNorm_eq {d : ℕ} (i : Fin d) (q : ℝ)
    (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    eLpNorm (qKernelDerivative i t) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (directionalNormConstant (fun _ : Fin 1 => i)
        (fun _ => true) q hq *
        Real.rpow t (-(3 / 2 + 2 * (d : ℝ) * (1 - 1 / q)))) := by
  have h := directional_signed_eLpNorm_eq_ofReal
    (fun _ : Fin 1 => i) (fun _ => true) t ht q hq
  change eLpNorm (fun y => directionalKernelDerivative
      (fun _ : Fin 1 => i) (fun _ => true) t y) (ENNReal.ofReal q) volume = _
  simpa [qKernelDerivative] using h

private theorem pKernelDerivative_eLpNorm_eq {d : ℕ} (i : Fin d) (q : ℝ)
    (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    eLpNorm (pKernelDerivative i t) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (directionalNormConstant (fun _ : Fin 1 => i)
        (fun _ => false) q hq *
        Real.rpow t (-(1 / 2 + 2 * (d : ℝ) * (1 - 1 / q)))) := by
  have h := directional_signed_eLpNorm_eq_ofReal
    (fun _ : Fin 1 => i) (fun _ => false) t ht q hq
  change eLpNorm (fun y => directionalKernelDerivative
      (fun _ : Fin 1 => i) (fun _ => false) t y) (ENNReal.ofReal q) volume = _
  simpa [pKernelDerivative] using h

private theorem rpow_k1_shift {t a : ℝ} (ht : 0 < t) :
    t * Real.rpow t (-(3 / 2 + a)) = Real.rpow t (-(1 / 2 + a)) := by
  calc
    t * Real.rpow t (-(3 / 2 + a)) =
        Real.rpow t 1 * Real.rpow t (-(3 / 2 + a)) := by
          congr 1
          exact (Real.rpow_one t).symm
    _ = Real.rpow t (1 + -(3 / 2 + a)) := (Real.rpow_add ht _ _).symm
    _ = Real.rpow t (-(1 / 2 + a)) := by congr 1; ring

private theorem kernelDerivativeField_apply_local {d : ℕ} (t : ℝ) (ht : 0 < t)
    (y : GKEK.Phase d) (j : Fin d) :
    kernelDerivativeField (t, y) j =
      t * directionalKernelDerivative (fun _ : Fin 1 => j) (fun _ => true) t y +
        directionalKernelDerivative (fun _ : Fin 1 => j) (fun _ => false) t y := by
  have hq := gradientQ_coordinate_eq_phaseFDeriv t ht y.q y.p j
  have hp := gradientP_coordinate_eq_phaseFDeriv t ht y.q y.p j
  have hq' : GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, y) j =
      fderiv ℝ (fun z : GKEK.Phase d => retardedKernel t z) y
        (GKEK.Phase.mk (EuclideanSpace.single j 1) 0) := by
    simpa only [phase_mk_qp] using hq
  have hp' : GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, y) j =
      fderiv ℝ (fun z : GKEK.Phase d => retardedKernel t z) y
        (GKEK.Phase.mk 0 (EuclideanSpace.single j 1)) := by
    simpa only [phase_mk_qp] using hp
  unfold kernelDerivativeField
  change t * GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, y) j +
      GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, y) j = _
  rw [hq', hp']
  simp [directionalKernelDerivative, iteratedFDeriv_one_apply]

private theorem kernelDerivativeField_coordinate_eLpNorm_bound {d : ℕ}
    (i : Fin d) (q : ℝ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    eLpNorm (fun y => kernelDerivativeField (t, y) i)
      (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((directionalNormConstant (fun _ : Fin 1 => i)
        (fun _ => true) q hq + directionalNormConstant (fun _ : Fin 1 => i)
        (fun _ => false) q hq) *
        Real.rpow t (-((1 / 2 : ℝ) + 2 * (d : ℝ) * (1 - 1 / q)))) := by
  let dx := qKernelDerivative i t
  let dv := pKernelDerivative i t
  let α : ℝ := 2 * (d : ℝ) * (1 - 1 / q)
  let cx := directionalNormConstant (fun _ : Fin 1 => i) (fun _ => true) q hq
  let cv := directionalNormConstant (fun _ : Fin 1 => i) (fun _ => false) q hq
  have hcoord : (fun y => kernelDerivativeField (t, y) i) =
      fun y => t * dx y + dv y := by
    funext y
    exact kernelDerivativeField_apply_local t ht y i
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal q :=
    by simpa using ENNReal.ofReal_le_ofReal hq
  have htri := eLpNorm_add_le (f := fun y : GKEK.Phase d => t * dx y)
    (g := dv) (μ := volume) hp1
  have hmul : eLpNorm (fun y : GKEK.Phase d => t * dx y)
      (ENNReal.ofReal q) volume =
      ENNReal.ofReal t * eLpNorm dx (ENNReal.ofReal q) volume := by
    change eLpNorm (t • dx) (ENNReal.ofReal q) volume = _
    rw [eLpNorm_const_smul]
    simp [Real.eNorm_eq_ofReal_abs, abs_of_pos ht]
  have hdx := qKernelDerivative_eLpNorm_eq i q hq t ht
  have hdv := pKernelDerivative_eLpNorm_eq i q hq t ht
  have hcxdef : directionalNormConstant (fun _ : Fin 1 => i)
      (fun _ => true) q hq = cx := rfl
  have hcvdef : directionalNormConstant (fun _ : Fin 1 => i)
      (fun _ => false) q hq = cv := rfl
  rw [hcxdef] at hdx
  rw [hcvdef] at hdv
  have hcx : 0 ≤ cx := by
    exact directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => true) q hq
  have hcv : 0 ≤ cv := by
    exact directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => false) q hq
  have hrpowx : 0 < Real.rpow t (-(3 / 2 + α)) := Real.rpow_pos_of_pos ht _
  have hrpowv : 0 < Real.rpow t (-(1 / 2 + α)) := Real.rpow_pos_of_pos ht _
  have htermx : 0 ≤ t * (cx * Real.rpow t (-(3 / 2 + α))) :=
    mul_nonneg (le_of_lt ht) (mul_nonneg hcx hrpowx.le)
  have htermv : 0 ≤ cv * Real.rpow t (-(1 / 2 + α)) :=
    mul_nonneg hcv hrpowv.le
  rw [hcoord]
  calc
    eLpNorm (fun y => t * dx y + dv y) (ENNReal.ofReal q) volume ≤
        eLpNorm (fun y => t * dx y) (ENNReal.ofReal q) volume +
          eLpNorm dv (ENNReal.ofReal q) volume := htri
    _ = ENNReal.ofReal ((t * cx) * Real.rpow t (-(3 / 2 + α)) +
          cv * Real.rpow t (-(1 / 2 + α))) := by
      rw [hmul, hdx, hdv]
      calc
        ENNReal.ofReal t * ENNReal.ofReal (cx * Real.rpow t (-(3 / 2 + α))) +
            ENNReal.ofReal (cv * Real.rpow t (-(1 / 2 + α))) =
            ENNReal.ofReal (t * (cx * Real.rpow t (-(3 / 2 + α))) +
              cv * Real.rpow t (-(1 / 2 + α))) := by
                rw [← ENNReal.ofReal_mul (le_of_lt ht),
                  ← ENNReal.ofReal_add htermx htermv]
        _ = ENNReal.ofReal ((t * cx) * Real.rpow t (-(3 / 2 + α)) +
              cv * Real.rpow t (-(1 / 2 + α))) := by congr 1; ring
    _ = ENNReal.ofReal ((cx + cv) *
          Real.rpow t (-(1 / 2 + α))) := by
      congr 1
      calc
        (t * cx) * Real.rpow t (-(3 / 2 + α)) +
            cv * Real.rpow t (-(1 / 2 + α)) =
            cx * (t * Real.rpow t (-(3 / 2 + α))) +
              cv * Real.rpow t (-(1 / 2 + α)) := by ring
        _ = cx * Real.rpow t (-(1 / 2 + α)) +
              cv * Real.rpow t (-(1 / 2 + α)) := by rw [rpow_k1_shift ht]
        _ = (cx + cv) * Real.rpow t (-(1 / 2 + α)) := by rw [add_mul]
    _ = ENNReal.ofReal ((directionalNormConstant (fun _ : Fin 1 => i)
        (fun _ => true) q hq + directionalNormConstant (fun _ : Fin 1 => i)
        (fun _ => false) q hq) *
        Real.rpow t (-((1 / 2 : ℝ) + 2 * (d : ℝ) * (1 - 1 / q)))) := by
      congr 2

private noncomputable def kernelDerivativeLqConstant {d : ℕ} (q : ℝ)
    (hq : 1 ≤ q) : ℝ :=
  1 + ∑ i : Fin d,
    (directionalNormConstant (fun _ : Fin 1 => i) (fun _ => true) q hq +
      directionalNormConstant (fun _ : Fin 1 => i) (fun _ => false) q hq)

private theorem pos_eq_sum_single {d : ℕ} (x : GKEK.Pos d) :
    x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
  simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm

private theorem kernelDerivativeField_eLpNorm_bound {d : ℕ}
    (q : ℝ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    eLpNorm (fun y : GKEK.Phase d => kernelDerivativeField (t, y))
      (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (kernelDerivativeLqConstant (d := d) q hq *
        Real.rpow t (-((1 / 2 : ℝ) + 2 * (d : ℝ) * (1 - 1 / q)))) := by
  let p : ENNReal := ENNReal.ofReal q
  let R : ℝ := Real.rpow t (-((1 / 2 : ℝ) + 2 * (d : ℝ) * (1 - 1 / q)))
  let c : Fin d → ℝ := fun i =>
    directionalNormConstant (fun _ : Fin 1 => i) (fun _ => true) q hq +
      directionalNormConstant (fun _ : Fin 1 => i) (fun _ => false) q hq
  have hp1 : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal hq
  have hR : 0 < R := by dsimp [R]; exact Real.rpow_pos_of_pos ht _
  have hkernel : (fun y : GKEK.Phase d => kernelDerivativeField (t, y)) =
      fun y => ∑ i : Fin d,
        kernelDerivativeField (t, y) i • EuclideanSpace.single i (1 : ℝ) := by
    funext y
    exact pos_eq_sum_single _
  have htriangle := eLpNorm_sum_le (f := fun i : Fin d => fun y =>
      kernelDerivativeField (t, y) i • EuclideanSpace.single i (1 : ℝ))
    (s := Finset.univ) (p := p) (μ := volume) hp1
  have hsum_bound : (∑ i : Fin d, ENNReal.ofReal (c i * R)) ≤
      ENNReal.ofReal (kernelDerivativeLqConstant (d := d) q hq * R) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun i hi =>
      mul_nonneg (add_nonneg
        (directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => true) q hq)
        (directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => false) q hq)) hR.le)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [kernelDerivativeLqConstant, c]
    rw [← Finset.sum_mul]
    have hs : 0 ≤ ∑ i : Fin d,
        (directionalNormConstant (fun _ : Fin 1 => i) (fun _ => true) q hq +
          directionalNormConstant (fun _ : Fin 1 => i) (fun _ => false) q hq) :=
      Finset.sum_nonneg fun i hi => add_nonneg
        (directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => true) q hq)
        (directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => false) q hq)
    nlinarith [mul_nonneg hs hR.le]
  calc
    eLpNorm (fun y : GKEK.Phase d => kernelDerivativeField (t, y)) p volume =
        eLpNorm (fun y => ∑ i : Fin d,
          kernelDerivativeField (t, y) i • EuclideanSpace.single i (1 : ℝ)) p volume := by
            rw [hkernel]
    _ ≤ ∑ i : Fin d, eLpNorm (fun y =>
          kernelDerivativeField (t, y) i • EuclideanSpace.single i (1 : ℝ)) p volume := by
      calc
        eLpNorm (fun y => ∑ i : Fin d,
            kernelDerivativeField (t, y) i • EuclideanSpace.single i (1 : ℝ)) p volume =
          eLpNorm (∑ i : Fin d, fun y =>
            kernelDerivativeField (t, y) i • EuclideanSpace.single i (1 : ℝ)) p volume := by
              congr 1
              funext y
              simp
        _ ≤ ∑ i : Fin d, eLpNorm (fun y =>
            kernelDerivativeField (t, y) i • EuclideanSpace.single i (1 : ℝ)) p volume :=
          htriangle
    _ ≤ ∑ i : Fin d, eLpNorm (fun y => kernelDerivativeField (t, y) i) p volume := by
        apply Finset.sum_le_sum
        intro i hi
        have hcoord := kernelDerivativeField_coordinate_eLpNorm_bound i q hq t ht
        have hcoordfin : eLpNorm (fun y => kernelDerivativeField (t, y) i) p volume < ⊤ :=
          lt_of_le_of_lt (by simpa [p] using hcoord) (ENNReal.ofReal_lt_top)
        have hmeas : AEStronglyMeasurable
            (fun y => kernelDerivativeField (t, y) i) volume :=
          aestronglyMeasurable_of_eLpNorm_ne_top hcoordfin.ne
        exact eLpNorm_scalar_mul_const_le _ _ p volume hmeas (by simp)
    _ ≤ ∑ i : Fin d, ENNReal.ofReal (c i * R) := by
        apply Finset.sum_le_sum
        intro i hi
        have hcoord := kernelDerivativeField_coordinate_eLpNorm_bound i q hq t ht
        have hRpow : Real.rpow t (-((1 / 2 : ℝ) + 2 * (d : ℝ) * (1 - 1 / q))) = R := rfl
        simpa [p, c, R, hRpow] using hcoord
    _ ≤ ENNReal.ofReal (kernelDerivativeLqConstant (d := d) q hq * R) := hsum_bound

private noncomputable def coordinateFunctional {d : ℕ} (i : Fin d) :
    GKEK.Pos d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i

private theorem coordinateFunctional_norm_le {d : ℕ} (i : Fin d) :
    ‖coordinateFunctional i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  calc
    ‖coordinateFunctional i x‖ = |x i| := by simp [coordinateFunctional, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ := by simpa using euclidean_coordinate_abs_le_norm x i

private theorem scalarCLM_basis_repr {d : ℕ} (L : GKEK.Pos d →L[ℝ] ℝ) :
    L = ∑ i : Fin d, (L (EuclideanSpace.single i (1 : ℝ))) • coordinateFunctional i := by
  ext x
  rw [pos_eq_sum_single x]
  simp [coordinateFunctional, map_sum]

private noncomputable def qGradientL1Constant {d : ℕ} : ℝ :=
  1 + ∑ i : Fin d,
    directionalNormConstant (fun _ : Fin 1 => i) (fun _ => true) 1 (by norm_num)

private theorem qKernelDerivative_l1_eLpNorm_eq {d : ℕ} (i : Fin d)
    (t : ℝ) (ht : 0 < t) :
    eLpNorm (qKernelDerivative i t) 1 volume =
      ENNReal.ofReal (directionalNormConstant (fun _ : Fin 1 => i)
        (fun _ => true) 1 (by norm_num) * Real.rpow t (-(3 / 2 : ℝ))) := by
  have h := directional_signed_eLpNorm_eq_ofReal
    (fun _ : Fin 1 => i) (fun _ => true) t ht 1 (by norm_num)
  change eLpNorm (fun y => directionalKernelDerivative
      (fun _ : Fin 1 => i) (fun _ => true) t y) 1 volume = _
  simpa [qKernelDerivative] using h

private noncomputable def kernelXGradient {d : ℕ} (t : ℝ) :
    GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun y =>
  fderiv ℝ (fun x : GKEK.Pos d => retardedKernel t (GKEK.Phase.mk x y.p)) y.q

private theorem kernelXGradient_apply_basis {d : ℕ} (t : ℝ) (ht : 0 < t)
    (y : GKEK.Phase d) (i : Fin d) :
    kernelXGradient t y (EuclideanSpace.single i 1) = qKernelDerivative i t y := by
  change (fderiv ℝ (fun x : GKEK.Pos d =>
    retardedKernel t (GKEK.Phase.mk x y.p)) y.q) (EuclideanSpace.single i 1) = _
  rw [qSlice_fderiv_eq (fun z => retardedKernel t z) y.q y.p
    (EuclideanSpace.single i 1)
    ((kernelSmooth (d := d) (t := t) ht).contDiffAt.differentiableAt (by norm_num))]
  rw [phase_mk_qp]
  simp [qKernelDerivative, directionalKernelDerivative, iteratedFDeriv_one_apply]

private theorem kernelXGradient_eLpNorm_bound {d : ℕ} (t : ℝ) (ht : 0 < t) :
    eLpNorm (kernelXGradient (d := d) t) 1 volume ≤
      ENNReal.ofReal (qGradientL1Constant (d := d) * Real.rpow t (-(3 / 2 : ℝ))) := by
  let R : ℝ := Real.rpow t (-(3 / 2 : ℝ))
  let c : Fin d → ℝ := fun i =>
    directionalNormConstant (fun _ : Fin 1 => i) (fun _ => true) 1 (by norm_num)
  have hR : 0 < R := by dsimp [R]; exact Real.rpow_pos_of_pos ht _
  have hconst_nonneg : ∀ i : Fin d, 0 ≤ c i := by
    intro i
    exact directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => true) 1 (by norm_num)
  have hsum_bound : (∑ i : Fin d, ENNReal.ofReal (c i * R)) ≤
      ENNReal.ofReal (qGradientL1Constant (d := d) * R) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun i hi =>
      mul_nonneg (hconst_nonneg i) hR.le)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [qGradientL1Constant, c]
    rw [← Finset.sum_mul]
    have hs : 0 ≤ ∑ i : Fin d,
        directionalNormConstant (fun _ : Fin 1 => i) (fun _ => true) 1 (by norm_num) :=
      Finset.sum_nonneg fun i hi => hconst_nonneg i
    nlinarith [mul_nonneg hs hR.le]
  have hrep : kernelXGradient (d := d) t = fun y =>
      ∑ i : Fin d, (kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) •
        coordinateFunctional i := by
    funext y
    exact scalarCLM_basis_repr _
  have htriangle := eLpNorm_sum_le
    (f := fun i : Fin d => fun y =>
      (kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) • coordinateFunctional i)
    (s := Finset.univ) (p := (1 : ENNReal)) (μ := volume) (by norm_num)
  calc
    eLpNorm (kernelXGradient (d := d) t) 1 volume =
        eLpNorm (fun y => ∑ i : Fin d,
          (kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) • coordinateFunctional i)
          1 volume := by
            exact congrArg (fun f : GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ =>
              eLpNorm f 1 volume) hrep
    _ ≤ ∑ i : Fin d, eLpNorm (fun y =>
          (kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) • coordinateFunctional i)
          1 volume := by
      calc
        eLpNorm (fun y => ∑ i : Fin d,
            (kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) • coordinateFunctional i)
            1 volume =
          eLpNorm (∑ i : Fin d, fun y =>
            (kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) • coordinateFunctional i)
            1 volume := by
              congr 1
              funext y
              simp
        _ ≤ ∑ i : Fin d, eLpNorm (fun y =>
            (kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) • coordinateFunctional i)
            1 volume := htriangle
    _ ≤ ∑ i : Fin d, eLpNorm (fun y =>
          kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) 1 volume := by
      apply Finset.sum_le_sum
      intro i hi
      have hmeas : AEStronglyMeasurable (qKernelDerivative i t) volume :=
        (directionalKernelDerivative_continuous (fun _ : Fin 1 => i)
          (fun _ => true) t ht).aestronglyMeasurable
      have hmeas' : AEStronglyMeasurable
          (fun y => kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) volume := by
        convert hmeas using 1
        funext y
        exact kernelXGradient_apply_basis t ht y i
      exact eLpNorm_scalar_mul_const_le _ _ 1 volume hmeas'
        (coordinateFunctional_norm_le i)
    _ ≤ ∑ i : Fin d, ENNReal.ofReal (c i * R) := by
      apply Finset.sum_le_sum
      intro i hi
      have hfunc : (fun y => kernelXGradient t y (EuclideanSpace.single i (1 : ℝ))) =
          qKernelDerivative i t := by
        funext y
        exact kernelXGradient_apply_basis t ht y i
      have hcoeff := qKernelDerivative_l1_eLpNorm_eq i t ht
      rw [hfunc]
      simpa [c, R] using hcoeff.le
    _ ≤ ENNReal.ofReal (qGradientL1Constant (d := d) * R) := hsum_bound

private noncomputable def matrixUnit {d : ℕ} (i j : Fin d) :
    GKEK.Pos d →L[ℝ] GKEK.Pos d :=
  (PiLp.proj 2 (fun _ : Fin d => ℝ) i).smulRight
    (EuclideanSpace.single j (1 : ℝ))

private theorem matrixUnit_norm_le {d : ℕ} (i j : Fin d) :
    ‖matrixUnit i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖x i • EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 * ‖x‖
  rw [norm_smul]
  calc
    |x i| * ‖EuclideanSpace.single j (1 : ℝ)‖ = |x i| := by simp
    _ ≤ ‖x‖ := by simpa using euclidean_coordinate_abs_le_norm x i
    _ = 1 * ‖x‖ := by ring

private theorem sum_coordinate_single {d : ℕ} (v : GKEK.Pos d) (j : Fin d) :
    ∑ i : Fin d, v.ofLp i * (Pi.single i (1 : ℝ) : Fin d → ℝ) j = v.ofLp j := by
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp [hij]
  · simp

private theorem endomorphism_basis_repr {d : ℕ} (L : GKEK.Pos d →L[ℝ] GKEK.Pos d) :
    L = ∑ i : Fin d, ∑ j : Fin d,
      (L (EuclideanSpace.single i (1 : ℝ)) j) • matrixUnit i j := by
  ext x j
  rw [pos_eq_sum_single x]
  simp [matrixUnit, map_sum, sum_coordinate_single]

private theorem qqKernelDerivative_scaling {d : ℕ} (i j : Fin d)
    (t : ℝ) (ht : 0 < t) :
    eLpNorm (fun y => |qqKernelDerivative i j t y|) 1 volume < ⊤ ∧
    (eLpNorm (fun y => |qqKernelDerivative i j t y|) 1 volume).toReal =
      directionalNormConstant ![i, j] ![true, true] 1 (by norm_num) *
        Real.rpow t (-3 : ℝ) := by
  have h := directionalNormConstant_scaling
    (ix := ![i, j]) (isX := ![true, true]) 1 (by norm_num) t ht
  have hcard :
      (Finset.univ.filter (fun k : Fin 2 => ![true, true] k = true)).card = 2 := by
    decide
  rw [hcard] at h
  dsimp only at h
  norm_num at h
  simpa [qqKernelDerivative] using h

private theorem qpKernelDerivative_scaling {d : ℕ} (i j : Fin d)
    (t : ℝ) (ht : 0 < t) :
    eLpNorm (fun y => |qpKernelDerivative i j t y|) 1 volume < ⊤ ∧
    (eLpNorm (fun y => |qpKernelDerivative i j t y|) 1 volume).toReal =
      directionalNormConstant ![i, j] ![true, false] 1 (by norm_num) *
        Real.rpow t (-2 : ℝ) := by
  have h := directionalNormConstant_scaling
    (ix := ![i, j]) (isX := ![true, false]) 1 (by norm_num) t ht
  have hcard :
      (Finset.univ.filter (fun k : Fin 2 => ![true, false] k = true)).card = 1 := by
    decide
  rw [hcard] at h
  dsimp only at h
  norm_num at h
  simpa [qpKernelDerivative] using h

private theorem qqKernelDerivative_eLpNorm_eq {d : ℕ} (i j : Fin d)
    (t : ℝ) (ht : 0 < t) :
    eLpNorm (qqKernelDerivative i j t) 1 volume =
      ENNReal.ofReal (directionalNormConstant ![i, j] ![true, true] 1 (by norm_num) *
        Real.rpow t (-3 : ℝ)) := by
  have h := qqKernelDerivative_scaling i j t ht
  have hs := directional_signed_eLpNorm_eq_abs ![i, j] ![true, true] t ht 1
  calc
    eLpNorm (qqKernelDerivative i j t) 1 volume =
        eLpNorm (fun y => |qqKernelDerivative i j t y|) 1 volume := by
          change eLpNorm (directionalKernelDerivative ![i, j] ![true, true] t) 1 volume =
            eLpNorm (fun y => |directionalKernelDerivative ![i, j] ![true, true] t y|) 1 volume
          simpa using hs
    _ = ENNReal.ofReal
        (eLpNorm (fun y => |qqKernelDerivative i j t y|) 1 volume).toReal :=
          (ENNReal.ofReal_toReal h.1.ne).symm
    _ = _ := by rw [h.2]

private theorem qpKernelDerivative_eLpNorm_eq {d : ℕ} (i j : Fin d)
    (t : ℝ) (ht : 0 < t) :
    eLpNorm (qpKernelDerivative i j t) 1 volume =
      ENNReal.ofReal (directionalNormConstant ![i, j] ![true, false] 1 (by norm_num) *
        Real.rpow t (-2 : ℝ)) := by
  have h := qpKernelDerivative_scaling i j t ht
  have hs := directional_signed_eLpNorm_eq_abs ![i, j] ![true, false] t ht 1
  calc
    eLpNorm (qpKernelDerivative i j t) 1 volume =
        eLpNorm (fun y => |qpKernelDerivative i j t y|) 1 volume := by
          change eLpNorm (directionalKernelDerivative ![i, j] ![true, false] t) 1 volume =
            eLpNorm (fun y => |directionalKernelDerivative ![i, j] ![true, false] t y|) 1 volume
          simpa using hs
    _ = ENNReal.ofReal
        (eLpNorm (fun y => |qpKernelDerivative i j t y|) 1 volume).toReal :=
          (ENNReal.ofReal_toReal h.1.ne).symm
    _ = _ := by rw [h.2]

private noncomputable def kernelXDerivativeField {d : ℕ} (t : ℝ) :
    GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun y =>
  fderiv ℝ (fun x : GKEK.Pos d => kernelDerivativeField (t, GKEK.Phase.mk x y.p)) y.q

private theorem kernelXDerivativeField_apply_basis {d : ℕ} (t : ℝ) (ht : 0 < t)
    (y : GKEK.Phase d) (i j : Fin d) :
    (kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j =
      t * qqKernelDerivative i j t y + qpKernelDerivative i j t y := by
  change (fderiv ℝ (fun x : GKEK.Pos d =>
      kernelDerivativeField (t, GKEK.Phase.mk x y.p)) y.q
      (EuclideanSpace.single i (1 : ℝ))) j = _
  rw [derivativeField_xDerivative_component t ht y.q y.p i j]
  simp [phase_mk_qp, qqKernelDerivative, qpKernelDerivative,
    directionalKernelDerivative, iteratedFDeriv_two_apply]

private noncomputable def kernelXDerivativeL1Constant {d : ℕ} : ℝ :=
  1 + ∑ i : Fin d, ∑ j : Fin d,
    (directionalNormConstant ![i, j] ![true, true] 1 (by norm_num) +
      directionalNormConstant ![i, j] ![true, false] 1 (by norm_num))

private theorem kernelXDerivativeField_coordinate_eLpNorm_bound {d : ℕ}
    (t : ℝ) (ht : 0 < t) (i j : Fin d) :
    eLpNorm (fun y =>
      (kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) 1 volume ≤
      ENNReal.ofReal ((directionalNormConstant ![i, j] ![true, true] 1 (by norm_num) +
        directionalNormConstant ![i, j] ![true, false] 1 (by norm_num)) *
        Real.rpow t (-2 : ℝ)) := by
  let dx := qqKernelDerivative i j t
  let dv := qpKernelDerivative i j t
  let cx := directionalNormConstant ![i, j] ![true, true] 1 (by norm_num)
  let cv := directionalNormConstant ![i, j] ![true, false] 1 (by norm_num)
  have hcoord : (fun y =>
      (kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) =
      fun y => t * dx y + dv y := by
    funext y
    exact kernelXDerivativeField_apply_basis t ht y i j
  have hcx : 0 ≤ cx :=
    directionalNormConstant_nonneg ![i, j] ![true, true] 1 (by norm_num)
  have hcv : 0 ≤ cv :=
    directionalNormConstant_nonneg ![i, j] ![true, false] 1 (by norm_num)
  have htermx : 0 ≤ t * (cx * Real.rpow t (-3 : ℝ)) :=
    mul_nonneg (le_of_lt ht) (mul_nonneg hcx (Real.rpow_pos_of_pos ht _).le)
  have htermv : 0 ≤ cv * Real.rpow t (-2 : ℝ) :=
    mul_nonneg hcv (Real.rpow_pos_of_pos ht _).le
  have hshift : t * Real.rpow t (-3 : ℝ) = Real.rpow t (-2 : ℝ) := by
    convert rpow_k1_shift ht (a := 3 / 2) using 2 <;> norm_num
  have htri := eLpNorm_add_le (f := fun y : GKEK.Phase d => t * dx y)
    (g := dv) (μ := volume) (by norm_num : (1 : ENNReal) ≤ 1)
  have hmul : eLpNorm (fun y : GKEK.Phase d => t * dx y) 1 volume =
      ENNReal.ofReal t * eLpNorm dx 1 volume := by
    change eLpNorm (t • dx) 1 volume = _
    rw [eLpNorm_const_smul]
    simp [Real.eNorm_eq_ofReal_abs, abs_of_pos ht]
  have hdx := qqKernelDerivative_eLpNorm_eq i j t ht
  have hdv := qpKernelDerivative_eLpNorm_eq i j t ht
  have hcxdef : directionalNormConstant ![i, j] ![true, true] 1 (by norm_num) = cx := rfl
  have hcvdef : directionalNormConstant ![i, j] ![true, false] 1 (by norm_num) = cv := rfl
  rw [hcxdef] at hdx
  rw [hcvdef] at hdv
  have hrealShift : t * (cx * Real.rpow t (-3 : ℝ)) +
      cv * Real.rpow t (-2 : ℝ) = (cx + cv) * Real.rpow t (-2 : ℝ) := by
    calc
      t * (cx * Real.rpow t (-3 : ℝ)) + cv * Real.rpow t (-2 : ℝ) =
          cx * (t * Real.rpow t (-3 : ℝ)) + cv * Real.rpow t (-2 : ℝ) := by ring
      _ = cx * Real.rpow t (-2 : ℝ) + cv * Real.rpow t (-2 : ℝ) := by rw [hshift]
      _ = (cx + cv) * Real.rpow t (-2 : ℝ) := by ring
  have htriBound : eLpNorm (fun y => t * dx y + dv y) 1 volume ≤
      ENNReal.ofReal (t * (cx * Real.rpow t (-3 : ℝ)) +
        cv * Real.rpow t (-2 : ℝ)) := by
    calc
      eLpNorm (fun y => t * dx y + dv y) 1 volume ≤
          eLpNorm (fun y => t * dx y) 1 volume + eLpNorm dv 1 volume := htri
      _ = ENNReal.ofReal (t * (cx * Real.rpow t (-3 : ℝ)) +
            cv * Real.rpow t (-2 : ℝ)) := by
        rw [hmul, hdx, hdv]
        rw [← ENNReal.ofReal_mul (le_of_lt ht), ← ENNReal.ofReal_add htermx htermv]
  have hfinalBound : eLpNorm (fun y => t * dx y + dv y) 1 volume ≤
      ENNReal.ofReal ((cx + cv) * Real.rpow t (-2 : ℝ)) := by
    rw [← hrealShift]
    exact htriBound
  rw [hcoord]
  simpa [cx, cv] using hfinalBound

private theorem kernelXDerivativeField_eLpNorm_bound {d : ℕ} (t : ℝ) (ht : 0 < t) :
    eLpNorm (kernelXDerivativeField (d := d) t) 1 volume ≤
      ENNReal.ofReal (kernelXDerivativeL1Constant (d := d) * Real.rpow t (-2 : ℝ)) := by
  let R : ℝ := Real.rpow t (-2 : ℝ)
  let c : Fin d → Fin d → ℝ := fun i j =>
    directionalNormConstant ![i, j] ![true, true] 1 (by norm_num) +
      directionalNormConstant ![i, j] ![true, false] 1 (by norm_num)
  have hR : 0 < R := by dsimp [R]; exact Real.rpow_pos_of_pos ht _
  have hc : ∀ i j, 0 ≤ c i j := by
    intro i j
    exact add_nonneg
      (directionalNormConstant_nonneg ![i, j] ![true, true] 1 (by norm_num))
      (directionalNormConstant_nonneg ![i, j] ![true, false] 1 (by norm_num))
  have hsumreal : (∑ i : Fin d, ∑ j : Fin d, c i j * R) =
      (∑ i : Fin d, ∑ j : Fin d, c i j) * R := by
    calc
      (∑ i : Fin d, ∑ j : Fin d, c i j * R) =
          ∑ i : Fin d, (∑ j : Fin d, c i j) * R := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Finset.sum_mul Finset.univ (fun j : Fin d => c i j) R).symm
      _ = (∑ i : Fin d, ∑ j : Fin d, c i j) * R :=
        (Finset.sum_mul Finset.univ (fun i : Fin d => ∑ j : Fin d, c i j) R).symm
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, c i j :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => hc i j
  have hsumBound : (∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal (c i j * R)) ≤
      ENNReal.ofReal (kernelXDerivativeL1Constant (d := d) * R) := by
    have hinner (i : Fin d) :
        (∑ j : Fin d, ENNReal.ofReal (c i j * R)) =
          ENNReal.ofReal (∑ j : Fin d, c i j * R) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro j hj
      exact mul_nonneg (hc i j) hR.le
    have houter : (∑ i : Fin d, ENNReal.ofReal (∑ j : Fin d, c i j * R)) =
        ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin d, c i j * R) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro i hi
      exact Finset.sum_nonneg fun j hj => mul_nonneg (hc i j) hR.le
    rw [Finset.sum_congr rfl (fun i hi => hinner i), houter, hsumreal]
    apply ENNReal.ofReal_le_ofReal
    dsimp [kernelXDerivativeL1Constant]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have hrep : kernelXDerivativeField (d := d) t = fun y =>
      ∑ i : Fin d, ∑ j : Fin d,
        ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) •
          matrixUnit i j := by
    funext y
    exact endomorphism_basis_repr _
  have houter := eLpNorm_sum_le
    (f := fun i : Fin d => fun y => ∑ j : Fin d,
      ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) • matrixUnit i j)
    (s := Finset.univ) (p := (1 : ENNReal)) (μ := volume) (by norm_num)
  have hinner (i : Fin d) := eLpNorm_sum_le
    (f := fun j : Fin d => fun y =>
      ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) • matrixUnit i j)
    (s := Finset.univ) (p := (1 : ENNReal)) (μ := volume) (by norm_num)
  calc
    eLpNorm (kernelXDerivativeField (d := d) t) 1 volume =
        eLpNorm (fun y => ∑ i : Fin d, ∑ j : Fin d,
          ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) • matrixUnit i j)
          1 volume := by
            exact congrArg (fun f : GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d =>
              eLpNorm f 1 volume) hrep
    _ ≤ ∑ i : Fin d, eLpNorm (fun y => ∑ j : Fin d,
          ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) • matrixUnit i j)
          1 volume := by
      calc
        eLpNorm (fun y => ∑ i : Fin d, ∑ j : Fin d,
            ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) • matrixUnit i j)
            1 volume =
          eLpNorm (∑ i : Fin d, fun y => ∑ j : Fin d,
            ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) • matrixUnit i j)
            1 volume := by congr 1; funext y; simp
        _ ≤ _ := houter
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, eLpNorm (fun y =>
          ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) • matrixUnit i j)
          1 volume := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        eLpNorm (fun y => ∑ j : Fin d,
            ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) • matrixUnit i j)
            1 volume =
          eLpNorm (∑ j : Fin d, fun y =>
            ((kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) • matrixUnit i j)
            1 volume := by congr 1; funext y; simp
        _ ≤ _ := hinner i
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, eLpNorm (fun y =>
          (kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) 1 volume := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hcoeff := kernelXDerivativeField_coordinate_eLpNorm_bound t ht i j
      have hcoeffFinite : eLpNorm (fun y =>
          (kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) 1 volume < ⊤ :=
        lt_of_le_of_lt hcoeff (ENNReal.ofReal_lt_top)
      have hmeas : AEStronglyMeasurable (fun y =>
          (kernelXDerivativeField t y (EuclideanSpace.single i (1 : ℝ))) j) volume :=
        aestronglyMeasurable_of_eLpNorm_ne_top hcoeffFinite.ne
      exact eLpNorm_scalar_mul_const_le _ _ 1 volume hmeas (matrixUnit_norm_le i j)
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal (c i j * R) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hcoeff := kernelXDerivativeField_coordinate_eLpNorm_bound t ht i j
      simpa [c, R] using hcoeff
    _ ≤ ENNReal.ofReal (kernelXDerivativeL1Constant (d := d) * R) := hsumBound

private theorem vectorPairing_integral_eq_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {d : ℕ} (f k : α → GKEK.Pos d)
    (hf : ∀ i : Fin d, Integrable (fun y => f y i * k y i) μ) :
    ∫ y, inner ℝ (f y) (k y) ∂μ =
      ∑ i : Fin d, ∫ y, f y i * k y i ∂μ := by
  have hpoint (y : α) :
      inner ℝ (f y) (k y) = ∑ i : Fin d, f y i * k y i := by
    rw [PiLp.inner_apply]
    simp [mul_comm]
  calc
    ∫ y, inner ℝ (f y) (k y) ∂μ =
        ∫ y, ∑ i ∈ Finset.univ, f y i * k y i ∂μ := by
          apply integral_congr_ae
          filter_upwards with y
          simpa using hpoint y
    _ = ∑ i ∈ Finset.univ, ∫ y, f y i * k y i ∂μ :=
      integral_finsetSum Finset.univ (by
        intro i hi
        exact hf i)
    _ = ∑ i : Fin d, ∫ y, f y i * k y i ∂μ := by simp

private theorem qGradientL1Constant_ge_one {d : ℕ} :
    1 ≤ qGradientL1Constant (d := d) := by
  dsimp [qGradientL1Constant]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i hi
  exact directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => true) 1 (by norm_num)

private theorem kernelXDerivativeL1Constant_ge_one {d : ℕ} :
    1 ≤ kernelXDerivativeL1Constant (d := d) := by
  dsimp [kernelXDerivativeL1Constant]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact add_nonneg
    (directionalNormConstant_nonneg ![i, j] ![true, true] 1 (by norm_num))
    (directionalNormConstant_nonneg ![i, j] ![true, false] 1 (by norm_num))

private theorem kernelDerivativeLqConstant_ge_one {d : ℕ} (q : ℝ) (hq : 1 ≤ q) :
    1 ≤ kernelDerivativeLqConstant (d := d) q hq := by
  dsimp [kernelDerivativeLqConstant]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i hi
  exact add_nonneg
    (directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => true) q hq)
    (directionalNormConstant_nonneg (fun _ : Fin 1 => i) (fun _ => false) q hq)

private theorem eLpNorm_toReal_bound {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → F) (p : ENNReal) (μ : Measure α) (B : ℝ) (hB : 0 ≤ B)
    (h : eLpNorm f p μ ≤ ENNReal.ofReal B) :
    (eLpNorm f p μ < ⊤) ∧ (eLpNorm f p μ).toReal ≤ B := by
  refine ⟨lt_of_le_of_lt h ENNReal.ofReal_lt_top, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa [ENNReal.toReal_ofReal hB] using hreal

/-- The derivative kernel estimates: the vector derivative kernel estimates and componentwise
pairing identity (the derivative kernel estimates). -/
theorem derivativeKernelBounds {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ t : ℝ, 0 < t →
      let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
      let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
        z.1 • GKEK.gradQ G z + GKEK.gradP G z
      let dXk₁ : GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z =>
        fderiv ℝ (fun x : GKEK.Pos d => k₁ (t, GKEK.Phase.mk x z.p)) z.q
      let dXG : GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun z =>
        fderiv ℝ (fun x : GKEK.Pos d => retardedKernel t (GKEK.Phase.mk x z.p)) z.q
      (eLpNorm (fun z : GKEK.Phase d => k₁ (t, z)) (ENNReal.ofReal q) volume < ⊤) ∧
      (eLpNorm (fun z : GKEK.Phase d => k₁ (t, z)) (ENNReal.ofReal q) volume).toReal ≤
        Cq * Real.rpow t (-((1 / 2 : ℝ) + 2 * (d : ℝ) * (1 - 1 / q))) ∧
      (eLpNorm dXk₁ 1 volume < ⊤) ∧
      (eLpNorm dXk₁ 1 volume).toReal ≤ C * Real.rpow t (-2 : ℝ) ∧
      (eLpNorm dXG 1 volume < ⊤) ∧
      (eLpNorm dXG 1 volume).toReal ≤ C * Real.rpow t (-(3 / 2 : ℝ)) ∧
      ∀ F : ℝ × GKEK.Phase d → GKEK.Pos d, ∀ z : ℝ × GKEK.Phase d,
        (∀ i : Fin d, Integrable (fun z' =>
          (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) i * (F z') i) volume) →
        ∫ z', inner ℝ
          (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume =
          ∑ i : Fin d, ∫ z',
            (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) i * (F z') i ∂volume := by
  let C : ℝ := qGradientL1Constant (d := d) + kernelXDerivativeL1Constant (d := d)
  have hqGradOne := qGradientL1Constant_ge_one (d := d)
  have hXOne := kernelXDerivativeL1Constant_ge_one (d := d)
  have hC : 0 < C := by dsimp [C]; linarith
  have hCqGrad : qGradientL1Constant (d := d) ≤ C := by
    dsimp [C]
    linarith
  have hCX : kernelXDerivativeL1Constant (d := d) ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro q hq
  let Cq := kernelDerivativeLqConstant (d := d) q hq
  have hCq : 0 < Cq := lt_of_lt_of_le (by norm_num) (kernelDerivativeLqConstant_ge_one q hq)
  refine ⟨Cq, hCq, ?_⟩
  intro t ht
  dsimp only
  have hqRpow : 0 < Real.rpow t (-((1 / 2 : ℝ) +
      2 * (d : ℝ) * (1 - 1 / q))) := Real.rpow_pos_of_pos ht _
  have h2Rpow : 0 < Real.rpow t (-2 : ℝ) := Real.rpow_pos_of_pos ht _
  have h32Rpow : 0 < Real.rpow t (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
  have hKraw := kernelDerivativeField_eLpNorm_bound (d := d) q hq t ht
  have hKbound : eLpNorm (fun z : GKEK.Phase d =>
      t • GKEK.gradQ (fun w => retardedKernel w.1 w.2) (t, z) +
        GKEK.gradP (fun w => retardedKernel w.1 w.2) (t, z)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (Cq * Real.rpow t (-((1 / 2 : ℝ) +
        2 * (d : ℝ) * (1 - 1 / q)))) := by
    simpa [Cq, kernelDerivativeField] using hKraw
  have hKreal := eLpNorm_toReal_bound _ _ volume
    (Cq * Real.rpow t (-((1 / 2 : ℝ) + 2 * (d : ℝ) * (1 - 1 / q))))
    (mul_nonneg (le_of_lt hCq) hqRpow.le) hKbound
  have hXraw := kernelXDerivativeField_eLpNorm_bound (d := d) t ht
  have hXbound : eLpNorm (kernelXDerivativeField (d := d) t) 1 volume ≤
      ENNReal.ofReal (kernelXDerivativeL1Constant (d := d) * Real.rpow t (-2 : ℝ)) := hXraw
  have hXreal := eLpNorm_toReal_bound _ _ volume
    (kernelXDerivativeL1Constant (d := d) * Real.rpow t (-2 : ℝ))
    (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num) hXOne)) h2Rpow.le) hXbound
  have hXrealC : (eLpNorm (kernelXDerivativeField (d := d) t) 1 volume).toReal ≤
      C * Real.rpow t (-2 : ℝ) := by
    exact hXreal.2.trans (mul_le_mul_of_nonneg_right hCX h2Rpow.le)
  have hGraw := kernelXGradient_eLpNorm_bound (d := d) t ht
  have hGbound : eLpNorm (kernelXGradient (d := d) t) 1 volume ≤
      ENNReal.ofReal (qGradientL1Constant (d := d) * Real.rpow t (-(3 / 2 : ℝ))) := hGraw
  have hGreal := eLpNorm_toReal_bound _ _ volume
    (qGradientL1Constant (d := d) * Real.rpow t (-(3 / 2 : ℝ)))
    (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num) hqGradOne)) h32Rpow.le) hGbound
  have hGrealC : (eLpNorm (kernelXGradient (d := d) t) 1 volume).toReal ≤
      C * Real.rpow t (-(3 / 2 : ℝ)) := by
    exact hGreal.2.trans (mul_le_mul_of_nonneg_right hCqGrad h32Rpow.le)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [kernelDerivativeField] using hKreal.1
  · simpa [kernelDerivativeField] using hKreal.2
  · change eLpNorm (kernelXDerivativeField (d := d) t) 1 volume < ⊤
    exact hXreal.1
  · change (eLpNorm (kernelXDerivativeField (d := d) t) 1 volume).toReal ≤
      C * Real.rpow t (-2 : ℝ)
    exact hXrealC
  · change eLpNorm (kernelXGradient (d := d) t) 1 volume < ⊤
    exact hGreal.1
  · change (eLpNorm (kernelXGradient (d := d) t) 1 volume).toReal ≤
      C * Real.rpow t (-(3 / 2 : ℝ))
    exact hGrealC
  · intro F z hF
    exact vectorPairing_integral_eq_sum volume
      (fun z' =>
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 •
          GKEK.gradQ (fun w => retardedKernel w.1 w.2)
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
        GKEK.gradP (fun w => retardedKernel w.1 w.2)
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) F hF

end GKEK.Internal.Regularity
