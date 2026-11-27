/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrEqK1
public import GeometricKineticEK.Helper.Regularity.KrEqFubiniInv
public import GeometricKineticEK.Helper.Regularity.KrKPos
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Integrability of retarded convolutions -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Regularity

private noncomputable def repG {d : ℕ} : ℝ × GKEK.Phase d → ℝ :=
  fun z => retardedKernel z.1 z.2

private noncomputable def repK₁ {d : ℕ} : ℝ × GKEK.Phase d → GKEK.Pos d :=
  fun z => z.1 • GKEK.gradQ repG z + GKEK.gradP repG z

private theorem repPhaseQ_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
  change ContDiff ℝ ∞ ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
  exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff.comp contDiff_snd

private theorem repPhaseP_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
  change ContDiff ℝ ∞ ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
  exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff.comp contDiff_snd

private theorem repG_measurable {d : ℕ} :
    Measurable (repG (d := d)) := by
  change Measurable (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2)
  have hEq : (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2) = fun z =>
    if 0 < z.1 then
      Real.exp (Real.log (3 / (4 * Real.pi ^ 2 * z.1 ^ 4)) * ((d : ℝ) / 2)) *
        Real.exp (-(3 * ‖z.2.q - (z.1 / 2) • z.2.p‖ ^ 2 / z.1 ^ 3 +
          ‖z.2.p‖ ^ 2 / (4 * z.1))) else 0 := by
    funext z
    by_cases ht : 0 < z.1
    · simp [retardedKernel, ht, Real.rpow_def_of_pos (by positivity :
        0 < 3 / (4 * Real.pi ^ 2 * z.1 ^ 4))]
    · simp [retardedKernel, ht]
  rw [hEq]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  have hq : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    repPhaseQ_contDiff.continuous.measurable
  have hp : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    repPhaseP_contDiff.continuous.measurable
  fun_prop

private theorem repKernel_formula_contDiffOn {d : ℕ} :
    ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2)
      {z | 0 < z.1} := by
  have hformula : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      Real.rpow (3 / (4 * Real.pi ^ 2 * z.1 ^ 4)) ((d : ℝ) / 2) *
        Real.exp (-(3 * ‖z.2.q - (z.1 / 2) • z.2.p‖ ^ 2 / z.1 ^ 3 +
          ‖z.2.p‖ ^ 2 / (4 * z.1)))) {z | 0 < z.1} := by
    let base : ℝ × GKEK.Phase d → ℝ :=
      fun z => 3 / (4 * Real.pi ^ 2 * z.1 ^ 4)
    have hb : ContDiffOn ℝ ∞ base {z | 0 < z.1} := by
      dsimp [base]
      have hn : ContDiffOn ℝ ∞ (fun _ : ℝ × GKEK.Phase d => (3 : ℝ))
          {z | 0 < z.1} := contDiffOn_const
      have hd : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
          4 * Real.pi ^ 2 * z.1 ^ 4) {z | 0 < z.1} := by fun_prop
      have hd0 : ∀ z ∈ {z : ℝ × GKEK.Phase d | 0 < z.1},
          4 * Real.pi ^ 2 * z.1 ^ 4 ≠ 0 := by
        intro z hz
        have ht : 0 < z.1 := hz
        positivity
      exact hn.div hd hd0
    have hbase : ∀ z ∈ {z : ℝ × GKEK.Phase d | 0 < z.1}, base z ≠ 0 := by
      intro z hz
      have ht : 0 < z.1 := hz
      dsimp [base]
      positivity
    have hp := hb.rpow_const_of_ne (p := (d : ℝ) / 2) hbase
    let qshift : ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun z => z.2.q - (z.1 / 2) • z.2.p
    have hqshift : ContDiffOn ℝ ∞ qshift {z | 0 < z.1} := by
      exact ((repPhaseQ_contDiff (d := d)).sub
        ((contDiff_fst.div_const 2).smul repPhaseP_contDiff)).contDiffOn
    have hqnorm : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        ‖qshift z‖ ^ 2) {z | 0 < z.1} :=
      (contDiff_norm_sq ℝ).comp_contDiffOn hqshift
    have hpnorm : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        ‖z.2.p‖ ^ 2) {z | 0 < z.1} := by
      have hp : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p)
          {z | 0 < z.1} := repPhaseP_contDiff.contDiffOn
      exact (contDiff_norm_sq ℝ).comp_contDiffOn hp
    have ht3 : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1 ^ 3)
        {z | 0 < z.1} := by fun_prop
    have ht3ne : ∀ z ∈ {z : ℝ × GKEK.Phase d | 0 < z.1}, z.1 ^ 3 ≠ 0 := by
      intro z hz
      have ht : 0 < z.1 := hz
      positivity
    have ht4 : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => 4 * z.1)
        {z | 0 < z.1} := by fun_prop
    have ht4ne : ∀ z ∈ {z : ℝ × GKEK.Phase d | 0 < z.1}, 4 * z.1 ≠ 0 := by
      intro z hz
      have ht : 0 < z.1 := hz
      positivity
    have htermQ : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        (3 * ‖qshift z‖ ^ 2) / z.1 ^ 3) {z | 0 < z.1} := by
      exact (contDiffOn_const.mul hqnorm).div ht3 ht3ne
    have htermP : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        ‖z.2.p‖ ^ 2 / (4 * z.1)) {z | 0 < z.1} :=
      hpnorm.div ht4 ht4ne
    have he : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        Real.exp (-(3 * ‖z.2.q - (z.1 / 2) • z.2.p‖ ^ 2 / z.1 ^ 3 +
          ‖z.2.p‖ ^ 2 / (4 * z.1)))) {z | 0 < z.1} := by
      have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
          (3 * ‖qshift z‖ ^ 2) / z.1 ^ 3 + ‖z.2.p‖ ^ 2 / (4 * z.1))
          {z | 0 < z.1} := htermQ.add htermP
      convert hsum.neg.exp using 1
    convert hp.mul he using 1
  refine hformula.congr ?_
  intro z hz
  have ht : 0 < z.1 := hz
  simp [retardedKernel, ht]

private def repPhasePairLinear {d : ℕ} (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem repPhasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    repPhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private def repPhaseQInjection {d : ℕ} : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  repPhasePairLinear (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d) 0

private def repPhasePInjection {d : ℕ} : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  repPhasePairLinear 0 (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d)

private theorem repPhaseQInjection_add {d : ℕ} (x p : GKEK.Pos d) :
    repPhaseQInjection x + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p := by
  apply WithLp.ofLp_injective
  simp [repPhaseQInjection, repPhasePairLinear_apply, GKEK.Phase.mk, WithLp.ofLp_add]

private theorem repPhasePInjection_add {d : ℕ} (q x : GKEK.Pos d) :
    repPhasePInjection x + GKEK.Phase.mk q 0 = GKEK.Phase.mk q x := by
  apply WithLp.ofLp_injective
  simp [repPhasePInjection, repPhasePairLinear_apply, GKEK.Phase.mk, WithLp.ofLp_add]

private theorem repFderivAffineCompApply {E F G : Type*}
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

private theorem repQSliceFderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : GKEK.Phase d → F)
    (q p v : GKEK.Pos d) (hf : DifferentiableAt ℝ f (GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => f (GKEK.Phase.mk x p)) q v =
      fderiv ℝ f (GKEK.Phase.mk q p) (GKEK.Phase.mk v 0) := by
  let a : GKEK.Phase d := GKEK.Phase.mk 0 p
  have hpoint : repPhaseQInjection q + a = GKEK.Phase.mk q p := by
    simpa [a] using repPhaseQInjection_add q p
  have hfun : (fun x : GKEK.Pos d => f (GKEK.Phase.mk x p)) =
      fun x => f (repPhaseQInjection x + a) := by
    funext x
    rw [repPhaseQInjection_add]
  rw [hfun]
  have hf' : DifferentiableAt ℝ f (repPhaseQInjection q + a) := by
    rw [hpoint]
    exact hf
  rw [repFderivAffineCompApply f repPhaseQInjection a q v hf', hpoint]
  change fderiv ℝ f (GKEK.Phase.mk q p) (repPhaseQInjection v) = _
  simp [repPhaseQInjection, repPhasePairLinear_apply]

private theorem repPSliceFderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : GKEK.Phase d → F)
    (q p v : GKEK.Pos d) (hf : DifferentiableAt ℝ f (GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => f (GKEK.Phase.mk q x)) p v =
      fderiv ℝ f (GKEK.Phase.mk q p) (GKEK.Phase.mk 0 v) := by
  let a : GKEK.Phase d := GKEK.Phase.mk q 0
  have hpoint : repPhasePInjection p + a = GKEK.Phase.mk q p := by
    simpa [a] using repPhasePInjection_add q p
  have hfun : (fun x : GKEK.Pos d => f (GKEK.Phase.mk q x)) =
      fun x => f (repPhasePInjection x + a) := by
    funext x
    rw [repPhasePInjection_add]
  rw [hfun]
  have hf' : DifferentiableAt ℝ f (repPhasePInjection p + a) := by
    rw [hpoint]
    exact hf
  rw [repFderivAffineCompApply f repPhasePInjection a p v hf', hpoint]
  change fderiv ℝ f (GKEK.Phase.mk q p) (repPhasePInjection v) = _
  simp [repPhasePInjection, repPhasePairLinear_apply]

private theorem repGradientCoordinateEq {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left

private noncomputable def repQDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem repGradQCoordinate {d : ℕ} {z : ℝ × GKEK.Phase d}
    (ht : 0 < z.1) (i : Fin d) :
    GKEK.gradQ repG z i =
      fderiv ℝ (fun x : GKEK.Phase d => retardedKernel z.1 x) z.2
        (repQDirection i) := by
  change gradient (fun q => retardedKernel z.1 (GKEK.Phase.mk q z.2.p)) z.2.q i = _
  rw [repGradientCoordinateEq]
  exact repQSliceFderiv (fun x : GKEK.Phase d => retardedKernel z.1 x)
    z.2.q z.2.p (EuclideanSpace.single i 1)
    ((kernelSmooth (t := z.1) ht).contDiffAt.differentiableAt (by norm_num))

private noncomputable def repPDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem repGradPCoordinate {d : ℕ} {z : ℝ × GKEK.Phase d}
    (ht : 0 < z.1) (i : Fin d) :
    GKEK.gradP repG z i =
      fderiv ℝ (fun x : GKEK.Phase d => retardedKernel z.1 x) z.2
        (repPDirection i) := by
  change gradient (fun p => retardedKernel z.1 (GKEK.Phase.mk z.2.q p)) z.2.p i = _
  rw [repGradientCoordinateEq]
  exact repPSliceFderiv (fun x : GKEK.Phase d => retardedKernel z.1 x)
    z.2.q z.2.p (EuclideanSpace.single i 1)
    ((kernelSmooth (t := z.1) ht).contDiffAt.differentiableAt (by norm_num))

private theorem repKernelPhaseDerivative_contDiffOn {d : ℕ} :
    ContDiffOn ℝ 0
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Phase d => retardedKernel z.1 x) z.2)
      {z | 0 < z.1} := by
  let f : ℝ → GKEK.Phase d → ℝ := fun t x => retardedKernel t x
  have hG : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ) := by
    change ContDiffOn ℝ ∞
      (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2)
      (Set.Ioi 0 ×ˢ Set.univ)
    apply repKernel_formula_contDiffOn.mono
    intro z hz
    exact hz.1
  have hG1 : ContDiffOn ℝ (1 : ℕ∞ω) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ) :=
    hG.of_le (by norm_num)
  have hD := hG1.fderiv_right isOpen_univ (n := 0)
  have hsub : {z : ℝ × GKEK.Phase d | 0 < z.1} ⊆ Set.Ioi 0 ×ˢ Set.univ := by
    intro z hz
    exact ⟨hz, Set.mem_univ _⟩
  exact hD.mono hsub

private theorem repGradQ_continuousOn {d : ℕ} :
    ContinuousOn (fun z : ℝ × GKEK.Phase d => GKEK.gradQ repG z)
      {z | 0 < z.1} := by
  have hcoord (i : Fin d) :
      ContinuousOn (fun z : ℝ × GKEK.Phase d => GKEK.gradQ repG z i)
        {z | 0 < z.1} := by
    have hEval : ContDiffOn ℝ 0 (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Phase d => retardedKernel z.1 x) z.2
          (repQDirection i)) {z | 0 < z.1} :=
      repKernelPhaseDerivative_contDiffOn.clm_apply contDiffOn_const
    have hEvalCont : ContinuousOn (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Phase d => retardedKernel z.1 x) z.2
          (repQDirection i)) {z | 0 < z.1} := by
      simpa using hEval.continuousOn
    apply hEvalCont.congr
    intro z hz
    exact repGradQCoordinate hz i
  have hcoords : ContinuousOn
      (fun z : ℝ × GKEK.Phase d => fun i : Fin d => GKEK.gradQ repG z i)
      {z | 0 < z.1} := continuousOn_pi.mpr hcoord
  have htoLp : ContinuousOn
      (fun z : ℝ × GKEK.Phase d =>
        WithLp.toLp 2 (fun i : Fin d => GKEK.gradQ repG z i))
      {z | 0 < z.1} :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_continuousOn hcoords
  have hEq : (fun z : ℝ × GKEK.Phase d => GKEK.gradQ repG z) =
      fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradQ repG z i) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  rw [hEq]
  exact htoLp

private theorem repGradP_continuousOn {d : ℕ} :
    ContinuousOn (fun z : ℝ × GKEK.Phase d => GKEK.gradP repG z)
      {z | 0 < z.1} := by
  have hcoord (i : Fin d) :
      ContinuousOn (fun z : ℝ × GKEK.Phase d => GKEK.gradP repG z i)
        {z | 0 < z.1} := by
    have hEval : ContDiffOn ℝ 0 (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Phase d => retardedKernel z.1 x) z.2
          (repPDirection i)) {z | 0 < z.1} :=
      repKernelPhaseDerivative_contDiffOn.clm_apply contDiffOn_const
    have hEvalCont : ContinuousOn (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Phase d => retardedKernel z.1 x) z.2
          (repPDirection i)) {z | 0 < z.1} := by
      simpa using hEval.continuousOn
    apply hEvalCont.congr
    intro z hz
    exact repGradPCoordinate hz i
  have hcoords : ContinuousOn
      (fun z : ℝ × GKEK.Phase d => fun i : Fin d => GKEK.gradP repG z i)
      {z | 0 < z.1} := continuousOn_pi.mpr hcoord
  have htoLp : ContinuousOn
      (fun z : ℝ × GKEK.Phase d =>
        WithLp.toLp 2 (fun i : Fin d => GKEK.gradP repG z i))
      {z | 0 < z.1} :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_continuousOn hcoords
  have hEq : (fun z : ℝ × GKEK.Phase d => GKEK.gradP repG z) =
      fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradP repG z i) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  rw [hEq]
  exact htoLp

private theorem repK₁_continuousOn {d : ℕ} :
    ContinuousOn (repK₁ (d := d)) {z | 0 < z.1} := by
  change ContinuousOn (fun z : ℝ × GKEK.Phase d =>
    z.1 • GKEK.gradQ repG z + GKEK.gradP repG z) {z | 0 < z.1}
  exact (continuous_fst.continuousOn.smul repGradQ_continuousOn).add
    repGradP_continuousOn

private theorem repK₁_eq_zero_of_time_nonpos {d : ℕ}
    (z : ℝ × GKEK.Phase d) (ht : z.1 ≤ 0) : repK₁ z = 0 := by
  simp [repK₁, repG, GKEK.gradQ, GKEK.gradP, retardedKernel,
    not_lt.mpr ht, gradient]

private theorem repK₁_measurable {d : ℕ} :
    Measurable (repK₁ (d := d)) := by
  let s : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  have hEq : repK₁ = s.piecewise repK₁ 0 := by
    funext z
    by_cases hz : z ∈ s
    · simp [s, hz]
    · have ht : z.1 ≤ 0 := not_lt.mp hz
      simp [s, hz, repK₁_eq_zero_of_time_nonpos z ht]
  rw [hEq]
  apply ContinuousOn.measurable_piecewise
  · exact repK₁_continuousOn
  · exact continuousOn_const
  · exact measurableSet_lt measurable_const measurable_fst

private theorem repK₁_slice_integrable_bound {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      Integrable (fun x : GKEK.Phase d => repK₁ (t, x)) volume ∧
      (∫ x : GKEK.Phase d, ‖repK₁ (t, x)‖ ∂volume) ≤ C * Real.rpow t (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hq⟩ := derivativeKernelBounds (d := d)
  obtain ⟨C₁, hC₁, htBounds⟩ := hq 1 (by norm_num)
  refine ⟨C₁, hC₁, ?_⟩
  intro t ht
  have hbounds := htBounds t ht
  have hK₁eq : (fun x : GKEK.Phase d =>
      t • GKEK.gradQ (fun z => retardedKernel z.1 z.2) (t, x) +
        GKEK.gradP (fun z => retardedKernel z.1 z.2) (t, x)) =
      fun x => repK₁ (t, x) := by
    funext x
    rfl
  have hmeas : Measurable (fun x : GKEK.Phase d => repK₁ (t, x)) := by
    exact repK₁_measurable.comp (measurable_const.prodMk measurable_id)
  have hsm : AEStronglyMeasurable (fun x : GKEK.Phase d => repK₁ (t, x)) volume :=
    hmeas.aestronglyMeasurable
  have hfinite : ∫⁻ x : GKEK.Phase d, ‖repK₁ (t, x)‖ₑ ∂volume < ⊤ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hsm]
    simpa only [hK₁eq, ENNReal.ofReal_one] using hbounds.1
  have hInt : Integrable (fun x : GKEK.Phase d => repK₁ (t, x)) volume := by
    refine ⟨hsm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact hfinite
  have hnorm : ∫ x : GKEK.Phase d, ‖repK₁ (t, x)‖ ∂volume =
      (∫⁻ x : GKEK.Phase d, ‖repK₁ (t, x)‖ₑ ∂volume).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
      hInt.norm.aestronglyMeasurable]
    congr 1
    apply lintegral_congr_ae
    filter_upwards with x
    simp
  refine ⟨hInt, ?_⟩
  rw [hnorm, ← eLpNorm_one_eq_lintegral_eNorm hsm]
  have hbound₀ : (eLpNorm (fun x : GKEK.Phase d => repK₁ (t, x)) 1 volume).toReal ≤
      C₁ * Real.rpow t (-(1 / 2 + 2 * (d : ℝ) * (1 - 1 / 1))) := by
    simpa only [hK₁eq, ENNReal.ofReal_one] using hbounds.2.1
  calc
    (eLpNorm (fun x : GKEK.Phase d => repK₁ (t, x)) 1 volume).toReal ≤
        C₁ * Real.rpow t (-(1 / 2 + 2 * (d : ℝ) * (1 - 1 / 1))) := hbound₀
    _ = C₁ * Real.rpow t (-1 / 2 : ℝ) := by congr 1; norm_num

private theorem repG_band_integrable {d : ℕ} {c : ℝ} :
    IntegrableOn (fun z : ℝ × GKEK.Phase d => |repG z|)
      {z | 0 < z.1 ∧ z.1 ≤ c} volume := by
  let I : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1 ∧ z.1 ≤ c}
  let H : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ I then |repG z| else 0
  have hI : MeasurableSet I := by
    dsimp [I]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hH : Measurable H := by
    dsimp [H]
    exact Measurable.ite hI (repG_measurable.abs) measurable_const
  have hHsm : AEStronglyMeasurable H ((volume : Measure ℝ).prod volume) :=
    hH.aestronglyMeasurable
  have hsection : ∀ᵐ t ∂(volume : Measure ℝ),
      Integrable (fun x : GKEK.Phase d => H (t, x)) volume := by
    filter_upwards with t
    by_cases ht : t ∈ Set.Ioc 0 c
    · have hpos : 0 < t := ht.1
      have hmass := kernelMassOne (d := d) (t := t) hpos
      have hGInt : Integrable (fun x : GKEK.Phase d => retardedKernel t x) volume :=
        integrable_of_integral_eq_one hmass
      have habs : Integrable (fun x : GKEK.Phase d => |retardedKernel t x|) volume := by
        simpa only [Real.norm_eq_abs] using hGInt.norm
      have htime : 0 < t ∧ t ≤ c := ⟨ht.1, ht.2⟩
      simpa [H, I, htime, repG] using habs
    · have htime : ¬ (0 < t ∧ t ≤ c) := by simpa using ht
      simp [H, I, htime]
  have htimeEq : (fun t : ℝ => ∫ x : GKEK.Phase d, ‖H (t, x)‖ ∂volume) =
      Set.indicator (Set.Ioc 0 c) (fun _ : ℝ => (1 : ℝ)) := by
    funext t
    by_cases ht : t ∈ Set.Ioc 0 c
    · have hpos : 0 < t := ht.1
      have hmass := kernelMassOne (d := d) (t := t) hpos
      have htime : 0 < t ∧ t ≤ c := ⟨ht.1, ht.2⟩
      calc
        (∫ x : GKEK.Phase d, ‖H (t, x)‖ ∂volume) =
            ∫ x : GKEK.Phase d, retardedKernel t x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          simp [H, I, htime, repG, Real.norm_eq_abs,
            abs_of_nonneg (le_of_lt (kernelPositive hpos x))]
        _ = 1 := hmass
        _ = Set.indicator (Set.Ioc 0 c) (fun _ : ℝ => (1 : ℝ)) t := by
          simp [Set.indicator, ht]
    · have htime : ¬ (0 < t ∧ t ≤ c) := by simpa using ht
      simp [H, I, htime, Set.indicator, ht]
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 c) volume := by
    exact integrableOn_const (by simp)
  have htime : Integrable (fun t : ℝ => ∫ x : GKEK.Phase d, ‖H (t, x)‖ ∂volume)
      (volume : Measure ℝ) := by
    rw [htimeEq]
    exact hconst.integrable_indicator measurableSet_Ioc
  have hprod : Integrable H ((volume : Measure ℝ).prod volume) :=
    (integrable_prod_iff hHsm).2 ⟨hsection, htime⟩
  have hfull : Integrable H (volume : Measure (ℝ × GKEK.Phase d)) := by
    rw [Measure.volume_eq_prod]
    exact hprod
  have hindicator : Integrable (I.indicator (fun z : ℝ × GKEK.Phase d => |repG z|))
      (volume : Measure (ℝ × GKEK.Phase d)) := by
    apply hfull.congr
    filter_upwards with z
    by_cases hz : z ∈ I <;> simp [H, hz]
  exact (integrable_indicator_iff hI).1 hindicator

private theorem repK₁_band_integrable {d : ℕ} {c : ℝ} :
    IntegrableOn (fun z : ℝ × GKEK.Phase d => ‖repK₁ z‖)
      {z | 0 < z.1 ∧ z.1 ≤ c} volume := by
  let I : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1 ∧ z.1 ≤ c}
  by_cases hc : 0 < c
  · let H : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ I then ‖repK₁ z‖ else 0
    obtain ⟨C₁, hC₁, hUniform⟩ := repK₁_slice_integrable_bound (d := d)
    have hI : MeasurableSet I := by
      dsimp [I]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    have hH : Measurable H := by
      dsimp [H]
      exact Measurable.ite hI (repK₁_measurable.norm) measurable_const
    have hHsm : AEStronglyMeasurable H ((volume : Measure ℝ).prod volume) :=
      hH.aestronglyMeasurable
    have hsection : ∀ᵐ t ∂(volume : Measure ℝ),
        Integrable (fun x : GKEK.Phase d => H (t, x)) volume := by
      filter_upwards with t
      by_cases ht : t ∈ Set.Ioc 0 c
      · have htime : 0 < t ∧ t ≤ c := ⟨ht.1, ht.2⟩
        have hslice := (hUniform t ht.1).1
        have hnorm : Integrable (fun x : GKEK.Phase d => ‖repK₁ (t, x)‖) volume :=
          hslice.norm
        simpa [H, I, htime] using hnorm
      · have htime : ¬ (0 < t ∧ t ≤ c) := by simpa using ht
        simp [H, I, htime]
    have hpow : IntegrableOn (fun t : ℝ => Real.rpow t (-1 / 2 : ℝ))
        (Set.Ioc 0 c) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff hc).2 (by norm_num)
    let M : ℝ → ℝ := Set.indicator (Set.Ioc 0 c)
      (fun t : ℝ => C₁ * Real.rpow t (-1 / 2 : ℝ))
    have hM : Integrable M (volume : Measure ℝ) := by
      have hmul : IntegrableOn (fun t : ℝ => C₁ * Real.rpow t (-1 / 2 : ℝ))
          (Set.Ioc 0 c) volume := hpow.const_mul C₁
      simpa [M] using hmul.integrable_indicator measurableSet_Ioc
    have htime : AEStronglyMeasurable
        (fun t : ℝ => ∫ x : GKEK.Phase d, ‖H (t, x)‖ ∂volume) (volume : Measure ℝ) :=
      hHsm.norm.integral_prod_right'
    have hle : ∀ t : ℝ,
        ‖∫ x : GKEK.Phase d, ‖H (t, x)‖ ∂volume‖ ≤ M t := by
      intro t
      by_cases ht : t ∈ Set.Ioc 0 c
      · have htpos : 0 < t := ht.1
        have htime' : 0 < t ∧ t ≤ c := ⟨ht.1, ht.2⟩
        have hnonneg : 0 ≤ ∫ x : GKEK.Phase d, ‖H (t, x)‖ ∂volume :=
          integral_nonneg_of_ae (ae_of_all _ fun _ => norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        calc
          (∫ x : GKEK.Phase d, ‖H (t, x)‖ ∂volume) =
              ∫ x : GKEK.Phase d, ‖repK₁ (t, x)‖ ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            simp [H, I, htime']
          _ ≤ C₁ * Real.rpow t (-1 / 2 : ℝ) := (hUniform t htpos).2
          _ = M t := by simp [M, ht]
      · have htime' : ¬ (0 < t ∧ t ≤ c) := by simpa using ht
        simp [H, I, htime', M]
    have htimeInt : Integrable
        (fun t : ℝ => ∫ x : GKEK.Phase d, ‖H (t, x)‖ ∂volume) (volume : Measure ℝ) := by
      apply hM.mono' htime
      filter_upwards with t
      exact hle t
    have hprod : Integrable H ((volume : Measure ℝ).prod volume) :=
      (integrable_prod_iff hHsm).2 ⟨hsection, htimeInt⟩
    have hfull : Integrable H (volume : Measure (ℝ × GKEK.Phase d)) := by
      rw [Measure.volume_eq_prod]
      exact hprod
    have hindicator : Integrable (I.indicator (fun z : ℝ × GKEK.Phase d => ‖repK₁ z‖))
        (volume : Measure (ℝ × GKEK.Phase d)) := by
      apply hfull.congr
      filter_upwards with z
      by_cases hz : z ∈ I <;> simp [H, hz]
    exact (integrable_indicator_iff hI).1 hindicator
  · have hIempty : I = ∅ := by
      ext z
      simp only [I, Set.mem_ofPred_eq, mem_empty_iff_false]
      constructor
      · rintro ⟨hz0, hzc⟩
        exact not_lt_of_ge (le_of_not_gt hc) (lt_of_lt_of_le hz0 hzc)
      · intro hz
        exact hz.elim
    change IntegrableOn (fun z : ℝ × GKEK.Phase d => ‖repK₁ z‖) I volume
    rw [hIempty]
    exact integrableOn_empty

private theorem repLagTime {d : ℕ} (z z' : ℝ × GKEK.Phase d) :
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 = z.1 - z'.1 := by
  simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  ring

private theorem repContinuousPhaseMk {d : ℕ} :
    Continuous (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Continuous (fun x => WithLp.toLp 2 x)
  exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem repContinuousKolmogorovMul {d : ℕ} :
    Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul x.1 x.2) := by
  have ht : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.1 + x.2.1) := by fun_prop
  have hq1 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.q) :=
    repPhaseQ_contDiff.continuous.comp continuous_fst
  have hq2 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.2.2.q) :=
    repPhaseQ_contDiff.continuous.comp continuous_snd
  have hp1 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.p) :=
    repPhaseP_contDiff.continuous.comp continuous_fst
  have hp2 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.2.2.p) :=
    repPhaseP_contDiff.continuous.comp continuous_snd
  have ht2 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.2.1) := continuous_fst.comp continuous_snd
  have hq : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) :=
    hq1.add hq2 |>.add (ht2.smul hp1)
  have hp : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.p + x.2.2.p) := hp1.add hp2
  have hphase : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
        (x.1.2.p + x.2.2.p)) := repContinuousPhaseMk.comp (hq.prodMk hp)
  change Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
    (x.1.1 + x.2.1, GKEK.Phase.mk
      (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) (x.1.2.p + x.2.2.p)))
  exact ht.prodMk hphase

private theorem repMeasurableLagJoint {d : ℕ} :
    Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) p.2) := by
  have hinv : ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) :=
    (groupJacobians (d := d) (0, GKEK.Phase.mk 0 0)).2.2.2.2.2.1
  have hpair : Continuous (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      (GKEK.kolmogorovInv p.1, p.2)) :=
    (hinv.continuous.comp continuous_fst).prodMk continuous_snd
  exact (repContinuousKolmogorovMul.comp hpair).measurable

private theorem rep_lintegral_lag_restrict_le_band {d : ℕ} {b T : ℝ}
    {A : Set (ℝ × GKEK.Phase d)} (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T})
    (z' : ℝ × GKEK.Phase d) (hz' : b ≤ z'.1)
    (k : ℝ × GKEK.Phase d → ℝ≥0∞) (hk : Measurable k)
    (hkzero : ∀ z : ℝ × GKEK.Phase d, z.1 ≤ 0 → k z = 0) :
    ∫⁻ z in A, k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume ≤
      ∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b}, k z ∂volume := by
  let band : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1 ∧ z.1 ≤ T - b}
  have hband : MeasurableSet band := by
    dsimp [band]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hkb : Measurable (band.indicator k) := by
    exact Measurable.ite hband hk measurable_const
  have hpoint (z : ℝ × GKEK.Phase d) :
      A.indicator (fun x => k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') x)) z ≤
        (band.indicator k) (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) := by
    by_cases hzA : z ∈ A
    · have htime := hAT hzA
      by_cases hpos : 0 < (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
      · have hmem : GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z ∈ band := by
          change 0 < (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ∧
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ≤ T - b
          refine ⟨hpos, ?_⟩
          have htime' : z.1 ≤ T := by simpa using htime
          rw [repLagTime]
          linarith
        simp [Set.indicator, hzA, hmem]
      · have hnonpos : (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ≤ 0 :=
          le_of_not_gt hpos
        simp [Set.indicator, hzA, hkzero _ hnonpos]
    · simp [Set.indicator, hzA]
  calc
    ∫⁻ z in A, k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume =
        ∫⁻ z, A.indicator
          (fun x => k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') x)) z ∂volume := by
            rw [lintegral_indicator hA]
    _ ≤ ∫⁻ z, (band.indicator k)
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume :=
          lintegral_mono hpoint
    _ = ∫⁻ z, band.indicator k z ∂volume := (fubiniInv _ hkb).1 z'
    _ = ∫⁻ z in band, k z ∂volume := lintegral_indicator hband k

set_option linter.style.haveILetI false in
private theorem rep_convolution_product_integrable {d : ℕ} {b T : ℝ}
    {A : Set (ℝ × GKEK.Phase d)} (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T})
    {ν : Measure (ℝ × GKEK.Phase d)} [SFinite ν]
    (w : ℝ × GKEK.Phase d → ℝ≥0∞) (hw : AEMeasurable w ν)
    (hwfin : ∫⁻ y, w y ∂ν < ⊤)
    (hsupport : ∀ᵐ y ∂ν, w y = 0 ∨ b ≤ y.1)
    (k : ℝ × GKEK.Phase d → ℝ≥0∞) (hk : Measurable k)
    (hkzero : ∀ z : ℝ × GKEK.Phase d, z.1 ≤ 0 → k z = 0)
    (hband : ∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
      k z ∂volume < ⊤)
    (f : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ)
    (hf : AEStronglyMeasurable f (ν.prod volume))
    (hbound : ∀ᵐ p ∂(ν.prod volume), ‖f p‖ₑ ≤
      (A.indicator (fun z => k (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv p.1) z)) p.2) * w p.1) :
    Integrable f (ν.prod volume) ∧
      ∫⁻ p, ‖f p‖ₑ ∂(ν.prod volume) ≤
        (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          k z ∂volume) * ∫⁻ y, w y ∂ν := by
  haveI repDecidableA : DecidablePred (fun z : ℝ × GKEK.Phase d => z ∈ A) :=
    Classical.decPred _
  haveI repDecidableProdA : DecidablePred
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => p.2 ∈ A) :=
    Classical.decPred _
  let P : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun p =>
    (A.indicator (fun z => k (GKEK.kolmogorovMul
      (GKEK.kolmogorovInv p.1) z)) p.2) * w p.1
  have hP : AEMeasurable P (ν.prod volume) := by
    have hlag : Measurable (fun p : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) =>
          GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) p.2) := repMeasurableLagJoint
    have hcomp : Measurable (fun p : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) =>
          k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) p.2)) := hk.comp hlag
    have hcond : MeasurableSet (Prod.snd ⁻¹' A) :=
        hA.preimage (measurable_snd : Measurable
          (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => p.2))
    have hleft : Measurable (fun p : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => A.indicator
            (fun z => k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) z)) p.2) := by
      have heq : (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
            A.indicator (fun z => k (GKEK.kolmogorovMul
              (GKEK.kolmogorovInv p.1) z)) p.2) =
            (Prod.snd ⁻¹' A).indicator (fun p => k (GKEK.kolmogorovMul
              (GKEK.kolmogorovInv p.1) p.2)) := by
        funext p
        simp [Set.indicator]
      rw [heq]
      exact hcomp.indicator hcond
    convert hleft.aemeasurable.mul
      (hw.aestronglyMeasurable.comp_fst.aemeasurable) using 1
  have hPbound : ∫⁻ p, P p ∂(ν.prod volume) ≤
      (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b}, k z ∂volume) *
        ∫⁻ y, w y ∂ν := by
    rw [lintegral_prod _ hP]
    calc
      ∫⁻ y, ∫⁻ z, P (y, z) ∂volume ∂ν ≤
          ∫⁻ y,
            (∫⁻ z in A, k (GKEK.kolmogorovMul
              (GKEK.kolmogorovInv y) z) ∂volume) * w y ∂ν := by
                apply lintegral_mono_ae
                filter_upwards [hsupport] with y hy
                have hsec : AEMeasurable (fun z : ℝ × GKEK.Phase d =>
                    A.indicator (fun x => k (GKEK.kolmogorovMul
                      (GKEK.kolmogorovInv y) x)) z) volume := by
                  have hlag : Measurable (fun z : ℝ × GKEK.Phase d =>
                      GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) :=
                    (((groupJacobians (GKEK.kolmogorovInv y)).2.2.2.1).continuous).measurable
                  exact ((hk.comp hlag).indicator hA).aemeasurable
                rw [show (fun z : ℝ × GKEK.Phase d => P (y, z)) = fun z =>
                    (A.indicator (fun x => k (GKEK.kolmogorovMul
                      (GKEK.kolmogorovInv y) x)) z) * w y by rfl]
                rw [lintegral_mul_const'' _ hsec, lintegral_indicator hA]
      _ ≤ ∫⁻ y,
            (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
              k z ∂volume) * w y ∂ν := by
              apply lintegral_mono_ae
              filter_upwards [hsupport] with y hy
              rcases hy with hwzero | hy
              · simp [hwzero]
              · exact mul_le_mul_of_nonneg_right
                  (rep_lintegral_lag_restrict_le_band hA hAT y hy k hk hkzero)
                  (by positivity)
      _ = (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
            k z ∂volume) * ∫⁻ y, w y ∂ν := lintegral_const_mul'' _ hw
  have hEbound : ∫⁻ p, ‖f p‖ₑ ∂(ν.prod volume) ≤
      (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
        k z ∂volume) * ∫⁻ y, w y ∂ν :=
    (lintegral_mono_ae hbound).trans hPbound
  have hfin : ∫⁻ p, ‖f p‖ₑ ∂(ν.prod volume) < ⊤ := by
    exact lt_of_le_of_lt hEbound (ENNReal.mul_lt_top hband hwfin)
  have hInt : Integrable f (ν.prod volume) := by
    refine ⟨hf, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact hfin
  exact ⟨hInt, hEbound⟩

private theorem repG_band_lintegral_lt_top {d : ℕ} {c : ℝ} :
    ∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ c},
      ‖repG z‖ₑ ∂volume < ⊤ := by
  have h := repG_band_integrable (d := d) (c := c)
  have hfinite := h.hasFiniteIntegral
  change ∫⁻ z, ‖repG z‖ₑ ∂(volume.restrict
    {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ c}) < ⊤
  rw [hasFiniteIntegral_iff_eNorm] at hfinite
  simpa [Real.norm_eq_abs] using hfinite

private theorem repK₁_band_lintegral_lt_top {d : ℕ} {c : ℝ} :
    ∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ c},
      ‖repK₁ z‖ₑ ∂volume < ⊤ := by
  have h := repK₁_band_integrable (d := d) (c := c)
  have hfinite := h.hasFiniteIntegral
  change ∫⁻ z, ‖repK₁ z‖ₑ ∂(volume.restrict
    {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ c}) < ⊤
  rw [hasFiniteIntegral_iff_eNorm] at hfinite
  simpa using hfinite

private noncomputable def repScalarCutoffIntegrand {d : ℕ}
    (h : ℝ × GKEK.Phase d → ℝ) (A : Set (ℝ × GKEK.Phase d))
    (p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) : ℝ :=
  A.indicator (fun z => repG (GKEK.kolmogorovMul
    (GKEK.kolmogorovInv p.1) z) * h p.1) p.2

private noncomputable def repVectorCutoffIntegrand {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (A : Set (ℝ × GKEK.Phase d))
    (p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) : ℝ :=
  A.indicator (fun z => inner ℝ (repK₁ (GKEK.kolmogorovMul
    (GKEK.kolmogorovInv p.1) z)) (F p.1)) p.2

private noncomputable def repMeasureCutoffIntegrand {d : ℕ}
    (A : Set (ℝ × GKEK.Phase d))
    (p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) : ℝ :=
  A.indicator (fun z => repG (GKEK.kolmogorovMul
    (GKEK.kolmogorovInv p.1) z)) p.2

private theorem rep_scalar_cutoff_product_integrable {d : ℕ} {b T : ℝ}
    (h : ℝ × GKEK.Phase d → ℝ) (hh : Integrable h)
    (hhSupport : ∀ z ∈ Function.support h, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T}) :
    Integrable (repScalarCutoffIntegrand h A) (volume.prod volume) ∧
      ∫⁻ p, ‖repScalarCutoffIntegrand h A p‖ₑ ∂(volume.prod volume) ≤
        (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          ‖repG z‖ₑ ∂volume) * ∫⁻ y, ‖h y‖ₑ ∂volume := by
  let w : ℝ × GKEK.Phase d → ℝ≥0∞ := fun y => ‖h y‖ₑ
  let k : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖repG z‖ₑ
  have hw : AEMeasurable w volume := hh.aestronglyMeasurable.eNorm
  have hwfin : ∫⁻ y, w y ∂volume < ⊤ := by
    simpa [w] using (hasFiniteIntegral_iff_eNorm).mp hh.hasFiniteIntegral
  have hsource : ∀ᵐ y ∂volume, w y = 0 ∨ b ≤ y.1 := by
    filter_upwards with y
    by_cases hhy : h y = 0
    · left
      simp [w, hhy]
    · right
      apply hhSupport y
      simpa [Function.support] using hhy
  have hk : Measurable k := by
    exact continuous_eNorm.measurable.comp repG_measurable
  have hkzero : ∀ z : ℝ × GKEK.Phase d, z.1 ≤ 0 → k z = 0 := by
    intro z hz
    simp [k, repG, retardedKernel, not_lt.mpr hz]
  have hband : ∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
      k z ∂volume < ⊤ := by
    simpa [k, repG] using repG_band_lintegral_lt_top (d := d) (c := T - b)
  have hbase : AEStronglyMeasurable
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        repG (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) p.2) * h p.1)
      (volume.prod volume) := by
    apply (repG_measurable.comp repMeasurableLagJoint).aestronglyMeasurable.mul
    exact hh.aestronglyMeasurable.comp_fst
  have hProdA : MeasurableSet (Prod.snd ⁻¹' A) :=
    hA.preimage (measurable_snd : Measurable
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => p.2))
  have hf : AEStronglyMeasurable (repScalarCutoffIntegrand h A) (volume.prod volume) := by
    have heq : repScalarCutoffIntegrand h A = (Prod.snd ⁻¹' A).indicator
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          repG (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) p.2) * h p.1) := by
      funext p
      by_cases hp : p.2 ∈ A
      · simp [repScalarCutoffIntegrand, Set.indicator, Set.mem_preimage, hp]
      · simp [repScalarCutoffIntegrand, Set.indicator, Set.mem_preimage, hp]
    rw [heq]
    exact hbase.indicator hProdA
  have hbound : ∀ᵐ p ∂(volume.prod volume),
      ‖repScalarCutoffIntegrand h A p‖ₑ ≤
        (A.indicator (fun z => k (GKEK.kolmogorovMul
          (GKEK.kolmogorovInv p.1) z)) p.2) * w p.1 := by
    filter_upwards with p
    by_cases hp : p.2 ∈ A
    · simp [repScalarCutoffIntegrand, Set.indicator, hp, k, w,
        eNorm_mul]
    · simp [repScalarCutoffIntegrand, Set.indicator, hp]
  exact rep_convolution_product_integrable hA hAT w hw hwfin hsource k hk hkzero
    hband (repScalarCutoffIntegrand h A) hf hbound

private theorem rep_vector_cutoff_product_integrable {d : ℕ} {b T : ℝ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (hF : Integrable F)
    (hFSupport : ∀ z ∈ Function.support F, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T}) :
    Integrable (repVectorCutoffIntegrand F A) (volume.prod volume) ∧
      ∫⁻ p, ‖repVectorCutoffIntegrand F A p‖ₑ ∂(volume.prod volume) ≤
        (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          ‖repK₁ z‖ₑ ∂volume) * ∫⁻ y, ‖F y‖ₑ ∂volume := by
  let w : ℝ × GKEK.Phase d → ℝ≥0∞ := fun y => ‖F y‖ₑ
  let k : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖repK₁ z‖ₑ
  have hw : AEMeasurable w volume := hF.aestronglyMeasurable.eNorm
  have hwfin : ∫⁻ y, w y ∂volume < ⊤ := by
    simpa [w] using (hasFiniteIntegral_iff_eNorm).mp hF.hasFiniteIntegral
  have hsource : ∀ᵐ y ∂volume, w y = 0 ∨ b ≤ y.1 := by
    filter_upwards with y
    by_cases hFy : F y = 0
    · left
      simp [w, hFy]
    · right
      apply hFSupport y
      simpa [Function.support] using hFy
  have hk : Measurable k := by
    exact continuous_eNorm.measurable.comp repK₁_measurable
  have hkzero : ∀ z : ℝ × GKEK.Phase d, z.1 ≤ 0 → k z = 0 := by
    intro z hz
    simp [k, repK₁_eq_zero_of_time_nonpos z hz]
  have hband : ∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
      k z ∂volume < ⊤ := by
    simpa [k] using repK₁_band_lintegral_lt_top (d := d) (c := T - b)
  have hK : AEStronglyMeasurable
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        repK₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) p.2))
      (volume.prod volume) :=
    (repK₁_measurable.comp repMeasurableLagJoint).aestronglyMeasurable
  have hbase : AEStronglyMeasurable
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        inner ℝ (repK₁ (GKEK.kolmogorovMul
          (GKEK.kolmogorovInv p.1) p.2)) (F p.1)) (volume.prod volume) := by
    exact continuous_inner.comp_aestronglyMeasurable
      (hK.prodMk hF.aestronglyMeasurable.comp_fst)
  have hProdA : MeasurableSet (Prod.snd ⁻¹' A) :=
    hA.preimage (measurable_snd : Measurable
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => p.2))
  have hf : AEStronglyMeasurable (repVectorCutoffIntegrand F A) (volume.prod volume) := by
    have heq : repVectorCutoffIntegrand F A = (Prod.snd ⁻¹' A).indicator
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          inner ℝ (repK₁ (GKEK.kolmogorovMul
            (GKEK.kolmogorovInv p.1) p.2)) (F p.1)) := by
      funext p
      by_cases hp : p.2 ∈ A
      · simp [repVectorCutoffIntegrand, Set.indicator, Set.mem_preimage, hp]
      · simp [repVectorCutoffIntegrand, Set.indicator, Set.mem_preimage, hp]
    rw [heq]
    exact hbase.indicator hProdA
  have hbound : ∀ᵐ p ∂(volume.prod volume),
      ‖repVectorCutoffIntegrand F A p‖ₑ ≤
        (A.indicator (fun z => k (GKEK.kolmogorovMul
          (GKEK.kolmogorovInv p.1) z)) p.2) * w p.1 := by
    filter_upwards with p
    by_cases hp : p.2 ∈ A
    · simp [repVectorCutoffIntegrand, Set.indicator, hp, k, w, eNorm_inner_le_eNorm]
    · simp [repVectorCutoffIntegrand, Set.indicator, hp]
  exact rep_convolution_product_integrable hA hAT w hw hwfin hsource k hk hkzero
    hband (repVectorCutoffIntegrand F A) hf hbound

private theorem rep_measure_cutoff_product_integrable {d : ℕ} {b T : ℝ}
    (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m]
    (hmSupport : ∀ z ∈ m.support, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T}) :
    Integrable (repMeasureCutoffIntegrand A) (m.prod volume) ∧
      ∫⁻ p, ‖repMeasureCutoffIntegrand A p‖ₑ ∂(m.prod volume) ≤
        (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          ‖repG z‖ₑ ∂volume) * (m Set.univ) := by
  let w : ℝ × GKEK.Phase d → ℝ≥0∞ := fun _ => 1
  let k : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖repG z‖ₑ
  have hw : AEMeasurable w m := aemeasurable_const
  have hwfin : ∫⁻ y, w y ∂m < ⊤ := by
    simp [w]
  have hsource : ∀ᵐ y ∂m, w y = 0 ∨ b ≤ y.1 := by
    filter_upwards [Measure.support_mem_ae] with y hy
    right
    exact hmSupport y hy
  have hk : Measurable k := continuous_eNorm.measurable.comp repG_measurable
  have hkzero : ∀ z : ℝ × GKEK.Phase d, z.1 ≤ 0 → k z = 0 := by
    intro z hz
    simp [k, repG, retardedKernel, not_lt.mpr hz]
  have hband : ∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
      k z ∂volume < ⊤ := by
    simpa [k] using repG_band_lintegral_lt_top (d := d) (c := T - b)
  have hbase : Measurable (fun p : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) =>
      repG (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) p.2)) :=
    repG_measurable.comp repMeasurableLagJoint
  have hProdA : MeasurableSet (Prod.snd ⁻¹' A) :=
    hA.preimage (measurable_snd : Measurable
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => p.2))
  have hf : AEStronglyMeasurable (repMeasureCutoffIntegrand A) (m.prod volume) := by
    have heq : repMeasureCutoffIntegrand A = (Prod.snd ⁻¹' A).indicator
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          repG (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) p.2)) := by
      funext p
      by_cases hp : p.2 ∈ A
      · simp [repMeasureCutoffIntegrand, Set.indicator, Set.mem_preimage, hp]
      · simp [repMeasureCutoffIntegrand, Set.indicator, Set.mem_preimage, hp]
    rw [heq]
    exact hbase.aestronglyMeasurable.indicator hProdA
  have hbound : ∀ᵐ p ∂(m.prod volume),
      ‖repMeasureCutoffIntegrand A p‖ₑ ≤
        (A.indicator (fun z => k (GKEK.kolmogorovMul
          (GKEK.kolmogorovInv p.1) z)) p.2) * w p.1 := by
    filter_upwards with p
    by_cases hp : p.2 ∈ A
    · simp [repMeasureCutoffIntegrand, Set.indicator, hp, k, w]
    · simp [repMeasureCutoffIntegrand, Set.indicator, hp]
  have hprod := rep_convolution_product_integrable hA hAT w hw hwfin hsource k hk hkzero
    hband (repMeasureCutoffIntegrand A) hf hbound
  refine ⟨hprod.1, ?_⟩
  calc
    ∫⁻ p, ‖repMeasureCutoffIntegrand A p‖ₑ ∂(m.prod volume) ≤
        (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          ‖repG z‖ₑ ∂volume) * ∫⁻ y, w y ∂m := hprod.2
    _ = (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          ‖repG z‖ₑ ∂volume) * (m Set.univ) := by simp [w]

private theorem rep_vector_cutoff_convolution_integrableOn {d : ℕ} {b T : ℝ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (hF : Integrable F)
    (hFSupport : ∀ z ∈ Function.support F, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T}) :
    IntegrableOn (fun z => ∫ y, inner ℝ
      (repK₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) (F y) ∂volume) A volume ∧
    ∫⁻ p, ‖repVectorCutoffIntegrand F A p‖ₑ ∂(volume.prod volume) ≤
      (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
        ‖repK₁ z‖ₑ ∂volume) * ∫⁻ y, ‖F y‖ₑ ∂volume := by
  have hp := rep_vector_cutoff_product_integrable F hF hFSupport A hA hAT
  have hpSwap := hp.1.swap
  have hconv := hpSwap.integral_prod_left
  have hEq : EqOn (fun z => ∫ y,
      repVectorCutoffIntegrand F A (y, z) ∂volume)
      (fun z => ∫ y, inner ℝ (repK₁ (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv y) z)) (F y) ∂volume) A := by
    intro z hz
    apply integral_congr_ae
    filter_upwards with y
    simp [repVectorCutoffIntegrand, Set.indicator, hz]
  refine ⟨hconv.integrableOn.congr_fun hEq hA, ?_⟩
  simpa [repVectorCutoffIntegrand] using hp.2

private theorem rep_measure_cutoff_convolution_integrableOn {d : ℕ} {b T : ℝ}
    (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m]
    (hmSupport : ∀ z ∈ m.support, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T}) :
    IntegrableOn (fun z => ∫ y, repG (GKEK.kolmogorovMul
      (GKEK.kolmogorovInv y) z) ∂m) A volume ∧
    ∫⁻ p, ‖repMeasureCutoffIntegrand A p‖ₑ ∂(m.prod volume) ≤
      (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
        ‖repG z‖ₑ ∂volume) * (m Set.univ) := by
  have hp := rep_measure_cutoff_product_integrable m hmSupport A hA hAT
  have hpSwap := hp.1.swap
  have hconv := hpSwap.integral_prod_left
  have hEq : EqOn (fun z => ∫ y, repMeasureCutoffIntegrand A (y, z) ∂m)
      (fun z => ∫ y, repG (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv y) z) ∂m) A := by
    intro z hz
    apply integral_congr_ae
    filter_upwards with y
    simp [repMeasureCutoffIntegrand, Set.indicator, hz]
  refine ⟨hconv.integrableOn.congr_fun hEq hA, ?_⟩
  simpa [repMeasureCutoffIntegrand] using hp.2

private theorem rep_scalar_convolution_sections {d : ℕ} {b : ℝ}
    (h : ℝ × GKEK.Phase d → ℝ) (hh : Integrable h)
    (hhSupport : ∀ z ∈ Function.support h, b ≤ z.1) :
    ∀ᵐ z ∂volume, Integrable (fun y =>
      repG (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) * h y) volume := by
  have hsections : ∀ᵐ z ∂volume, ∀ n : ℕ, Integrable
      (fun y => repScalarCutoffIntegrand h {z | z.1 ≤ (n : ℝ)} (y, z)) volume := by
    rw [ae_all_iff]
    intro n
    have hA : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 ≤ (n : ℝ)} :=
      measurableSet_le measurable_fst measurable_const
    have hprod := rep_scalar_cutoff_product_integrable h hh hhSupport
      {z | z.1 ≤ (n : ℝ)} hA (fun _ hz => hz)
    exact hprod.1.swap.prod_right_ae
  filter_upwards [hsections] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge z.1
  apply (hz n).congr
  filter_upwards with y
  simp [repScalarCutoffIntegrand, Set.indicator, hn]

private theorem rep_vector_convolution_sections {d : ℕ} {b : ℝ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (hF : Integrable F)
    (hFSupport : ∀ z ∈ Function.support F, b ≤ z.1) :
    ∀ᵐ z ∂volume, Integrable (fun y =>
      inner ℝ (repK₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) (F y)) volume := by
  have hsections : ∀ᵐ z ∂volume, ∀ n : ℕ, Integrable
      (fun y => repVectorCutoffIntegrand F {z | z.1 ≤ (n : ℝ)} (y, z)) volume := by
    rw [ae_all_iff]
    intro n
    have hA : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 ≤ (n : ℝ)} :=
      measurableSet_le measurable_fst measurable_const
    have hprod := rep_vector_cutoff_product_integrable F hF hFSupport
      {z | z.1 ≤ (n : ℝ)} hA (fun _ hz => hz)
    exact hprod.1.swap.prod_right_ae
  filter_upwards [hsections] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge z.1
  apply (hz n).congr
  filter_upwards with y
  simp [repVectorCutoffIntegrand, Set.indicator, hn]

private theorem rep_measure_convolution_sections {d : ℕ} {b : ℝ}
    (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m]
    (hmSupport : ∀ z ∈ m.support, b ≤ z.1) :
    ∀ᵐ z ∂volume, Integrable (fun y =>
      repG (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) m := by
  have hsections : ∀ᵐ z ∂volume, ∀ n : ℕ, Integrable
      (fun y => repMeasureCutoffIntegrand {z | z.1 ≤ (n : ℝ)} (y, z)) m := by
    rw [ae_all_iff]
    intro n
    have hA : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 ≤ (n : ℝ)} :=
      measurableSet_le measurable_fst measurable_const
    have hprod := rep_measure_cutoff_product_integrable m hmSupport
      {z | z.1 ≤ (n : ℝ)} hA (fun _ hz => hz)
    exact hprod.1.swap.prod_right_ae
  filter_upwards [hsections] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge z.1
  apply (hz n).congr
  filter_upwards with y
  simp [repMeasureCutoffIntegrand, Set.indicator, hn]

private theorem rep_product_output_norm_le {d : ℕ}
    {ν : Measure (ℝ × GKEK.Phase d)} [SFinite ν]
    {f : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ}
    (hf : Integrable f (ν.prod volume)) :
    ∫ z, ‖∫ y, f (y, z) ∂ν‖ ∂volume ≤
      (∫⁻ p, ‖f p‖ₑ ∂(ν.prod volume)).toReal := by
  let g : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ := fun p => f p.swap
  have hg : Integrable g (volume.prod ν) := by
    exact hf.swap
  have hconv : Integrable (fun z => ∫ y, f (y, z) ∂ν) volume := by
    exact hg.integral_prod_left
  have hnorm : Integrable (fun z => ∫ y, ‖f (y, z)‖ ∂ν) volume := by
    exact hg.norm.integral_prod_left
  calc
    ∫ z, ‖∫ y, f (y, z) ∂ν‖ ∂volume ≤
        ∫ z, ∫ y, ‖f (y, z)‖ ∂ν ∂volume := by
          apply integral_mono hconv.norm hnorm
          intro z
          exact norm_integral_le_integral_norm (fun y => f (y, z))
    _ = ∫ p, ‖g p‖ ∂(volume.prod ν) := (integral_prod _ hg.norm).symm
    _ = ∫ p, ‖f p‖ ∂(ν.prod volume) := by
          simp only [g]
          exact integral_prod_swap (fun p => ‖f p‖)
    _ = (∫⁻ p, ‖f p‖ₑ ∂(ν.prod volume)).toReal :=
          integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable

private theorem rep_cutoff_convolution_output_bound {d : ℕ}
    {ν : Measure (ℝ × GKEK.Phase d)} [SFinite ν]
    {A : Set (ℝ × GKEK.Phase d)} (hA : MeasurableSet A)
    {f : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ}
    (hf : Integrable f (ν.prod volume)) (E : ℝ≥0∞)
    (hEbound : ∫⁻ p, ‖f p‖ₑ ∂(ν.prod volume) ≤ E) (hEfin : E < ⊤)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (hEq : EqOn (fun z => ∫ y, f (y, z) ∂ν) φ A) :
    ∫ z in A, |φ z| ∂volume ≤ E.toReal := by
  let q : ℝ × GKEK.Phase d → ℝ := fun z => ∫ y, f (y, z) ∂ν
  have hq : Integrable q volume := by
    exact hf.swap.integral_prod_left
  have hqNorm : Integrable (fun z => ‖q z‖) volume := hq.norm
  have hset : ∫ z in A, |φ z| ∂volume = ∫ z in A, ‖q z‖ ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA] with z hz
    rw [← hEq hz]
    simp [q, Real.norm_eq_abs]
  calc
    ∫ z in A, |φ z| ∂volume = ∫ z in A, ‖q z‖ ∂volume := hset
    _ = ∫ z, A.indicator (fun z => ‖q z‖) z ∂volume := by
      rw [← integral_indicator hA]
    _ ≤ ∫ z, ‖q z‖ ∂volume := by
      apply integral_mono (hqNorm.indicator hA) hqNorm
      intro z
      by_cases hz : z ∈ A <;> simp [Set.indicator, hz]
    _ ≤ (∫⁻ p, ‖f p‖ₑ ∂(ν.prod volume)).toReal :=
      rep_product_output_norm_le hf
    _ ≤ E.toReal := ENNReal.toReal_mono (ne_of_lt hEfin) hEbound

private theorem repG_band_toReal {d : ℕ} {c : ℝ} :
    (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ c},
      ‖repG z‖ₑ ∂volume).toReal =
      ∫ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ c}, |repG z| ∂volume := by
  have h := repG_band_integrable (d := d) (c := c)
  simpa using
    (integral_norm_eq_lintegral_eNorm h.aestronglyMeasurable).symm

private theorem repK₁_band_toReal {d : ℕ} {c : ℝ} :
    (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ c},
      ‖repK₁ z‖ₑ ∂volume).toReal =
      ∫ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ c}, ‖repK₁ z‖ ∂volume := by
  have h := repK₁_band_integrable (d := d) (c := c)
  simpa using
    (integral_norm_eq_lintegral_eNorm h.aestronglyMeasurable).symm

private theorem rep_source_norm_toReal {d : ℕ} {ν : Measure (ℝ × GKEK.Phase d)}
    {V : Type*} [NormedAddCommGroup V] {g : ℝ × GKEK.Phase d → V}
    (hg : Integrable g ν) :
    (∫⁻ y, ‖g y‖ₑ ∂ν).toReal = ∫ y, ‖g y‖ ∂ν := by
  exact (integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable).symm

private theorem rep_scalar_cutoff_convolution_bound {d : ℕ} {b T : ℝ}
    (h : ℝ × GKEK.Phase d → ℝ) (hh : Integrable h)
    (hhSupport : ∀ z ∈ Function.support h, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T}) :
    ∫ z in A, |∫ y, repG (GKEK.kolmogorovMul
      (GKEK.kolmogorovInv y) z) * h y ∂volume| ∂volume ≤
      (∫ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b}, |repG z| ∂volume) *
        ∫ y, |h y| ∂volume := by
  have hp := rep_scalar_cutoff_product_integrable h hh hhSupport A hA hAT
  have hbandTop := repG_band_lintegral_lt_top (d := d) (c := T - b)
  have hsourceTop : ∫⁻ y, ‖h y‖ₑ ∂volume < ⊤ :=
    (hasFiniteIntegral_iff_eNorm).mp hh.hasFiniteIntegral
  let E : ℝ≥0∞ :=
    (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
      ‖repG z‖ₑ ∂volume) * ∫⁻ y, ‖h y‖ₑ ∂volume
  have hEtop : E < ⊤ := by
    exact ENNReal.mul_lt_top hbandTop hsourceTop
  have hEq : EqOn (fun z => ∫ y,
      repScalarCutoffIntegrand h A (y, z) ∂volume)
      (fun z => ∫ y, repG (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv y) z) * h y ∂volume) A := by
    intro z hz
    apply integral_congr_ae
    filter_upwards with y
    simp [repScalarCutoffIntegrand, Set.indicator, hz]
  have hbound := rep_cutoff_convolution_output_bound hA hp.1 E hp.2 hEtop
    (fun z => ∫ y, repG (GKEK.kolmogorovMul
      (GKEK.kolmogorovInv y) z) * h y ∂volume) hEq
  calc
    ∫ z in A, |∫ y, repG (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv y) z) * h y ∂volume| ∂volume ≤ E.toReal := hbound
    _ = (∫ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          |repG z| ∂volume) * ∫ y, ‖h y‖ ∂volume := by
      rw [ENNReal.toReal_mul,
        repG_band_toReal, rep_source_norm_toReal hh]
    _ = (∫ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          |repG z| ∂volume) * ∫ y, |h y| ∂volume := by simp [Real.norm_eq_abs]

private theorem rep_vector_cutoff_convolution_bound {d : ℕ} {b T : ℝ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (hF : Integrable F)
    (hFSupport : ∀ z ∈ Function.support F, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T}) :
    ∫ z in A, |∫ y, inner ℝ (repK₁
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) (F y) ∂volume| ∂volume ≤
      (∫ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
        ‖repK₁ z‖ ∂volume) * ∫ y, ‖F y‖ ∂volume := by
  have hp := rep_vector_cutoff_product_integrable F hF hFSupport A hA hAT
  have hbandTop := repK₁_band_lintegral_lt_top (d := d) (c := T - b)
  have hsourceTop : ∫⁻ y, ‖F y‖ₑ ∂volume < ⊤ :=
    (hasFiniteIntegral_iff_eNorm).mp hF.hasFiniteIntegral
  let E : ℝ≥0∞ :=
    (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
      ‖repK₁ z‖ₑ ∂volume) * ∫⁻ y, ‖F y‖ₑ ∂volume
  have hEtop : E < ⊤ := ENNReal.mul_lt_top hbandTop hsourceTop
  have hEq : EqOn (fun z => ∫ y,
      repVectorCutoffIntegrand F A (y, z) ∂volume)
      (fun z => ∫ y, inner ℝ (repK₁ (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv y) z)) (F y) ∂volume) A := by
    intro z hz
    apply integral_congr_ae
    filter_upwards with y
    simp [repVectorCutoffIntegrand, Set.indicator, hz]
  have hbound := rep_cutoff_convolution_output_bound hA hp.1 E hp.2 hEtop
    (fun z => ∫ y, inner ℝ (repK₁ (GKEK.kolmogorovMul
      (GKEK.kolmogorovInv y) z)) (F y) ∂volume) hEq
  calc
    ∫ z in A, |∫ y, inner ℝ (repK₁ (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv y) z)) (F y) ∂volume| ∂volume ≤ E.toReal := hbound
    _ = (∫ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          ‖repK₁ z‖ ∂volume) * ∫ y, ‖F y‖ ∂volume := by
      rw [ENNReal.toReal_mul, repK₁_band_toReal, rep_source_norm_toReal hF]

private theorem rep_measure_cutoff_convolution_bound {d : ℕ} {b T : ℝ}
    (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m]
    (hmSupport : ∀ z ∈ m.support, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T}) :
    ∫ z in A, |∫ y, repG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂m| ∂volume ≤
      (∫ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
        |repG z| ∂volume) * (m Set.univ).toReal := by
  have hp := rep_measure_cutoff_product_integrable m hmSupport A hA hAT
  have hbandTop := repG_band_lintegral_lt_top (d := d) (c := T - b)
  have hmassTop : m Set.univ < ⊤ := measure_lt_top m Set.univ
  let E : ℝ≥0∞ :=
    (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
      ‖repG z‖ₑ ∂volume) * (m Set.univ)
  have hEtop : E < ⊤ := ENNReal.mul_lt_top hbandTop hmassTop
  have hEq : EqOn (fun z => ∫ y,
      repMeasureCutoffIntegrand A (y, z) ∂m)
      (fun z => ∫ y, repG (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv y) z) ∂m) A := by
    intro z hz
    apply integral_congr_ae
    filter_upwards with y
    simp [repMeasureCutoffIntegrand, Set.indicator, hz]
  have hbound := rep_cutoff_convolution_output_bound hA hp.1 E hp.2 hEtop
    (fun z => ∫ y, repG (GKEK.kolmogorovMul
      (GKEK.kolmogorovInv y) z) ∂m) hEq
  calc
    ∫ z in A, |∫ y, repG (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv y) z) ∂m| ∂volume ≤ E.toReal := hbound
    _ = (∫ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
          |repG z| ∂volume) * (m Set.univ).toReal := by
      rw [ENNReal.toReal_mul, repG_band_toReal]

private theorem rep_scalar_convolution_zero {d : ℕ} {b T : ℝ}
    (h : ℝ × GKEK.Phase d → ℝ)
    (hhSupport : ∀ z ∈ Function.support h, b ≤ z.1)
    {z : ℝ × GKEK.Phase d} (hz : z.1 ≤ T) (hTb : T ≤ b) :
    ∫ y, repG (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) * h y ∂volume = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases hy : h y = 0
  · simp [hy]
  · have hySupport : y ∈ Function.support h := by
      simpa [Function.support] using hy
    have htime : (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).1 ≤ 0 := by
      rw [repLagTime]
      exact sub_nonpos.mpr (le_trans hz (le_trans hTb (hhSupport y hySupport)))
    simp [repG, retardedKernel, not_lt.mpr htime]

private theorem rep_vector_convolution_zero {d : ℕ} {b T : ℝ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hFSupport : ∀ z ∈ Function.support F, b ≤ z.1)
    {z : ℝ × GKEK.Phase d} (hz : z.1 ≤ T) (hTb : T ≤ b) :
    ∫ y, inner ℝ (repK₁
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) (F y) ∂volume = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases hy : F y = 0
  · simp [hy]
  · have hySupport : y ∈ Function.support F := by
      simpa [Function.support] using hy
    have htime : (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).1 ≤ 0 := by
      rw [repLagTime]
      exact sub_nonpos.mpr (le_trans hz (le_trans hTb (hFSupport y hySupport)))
    simp [repK₁_eq_zero_of_time_nonpos _ htime]

private theorem rep_measure_convolution_zero {d : ℕ} {b T : ℝ}
    (m : Measure (ℝ × GKEK.Phase d)) (hmSupport : ∀ z ∈ m.support, b ≤ z.1)
    {z : ℝ × GKEK.Phase d} (hz : z.1 ≤ T) (hTb : T ≤ b) :
    ∫ y, repG (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂m = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.support_mem_ae] with y hy
  have htime : (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).1 ≤ 0 := by
    rw [repLagTime]
    exact sub_nonpos.mpr (le_trans hz (le_trans hTb (hmSupport y hy)))
  simp [repG, retardedKernel, not_lt.mpr htime]

private theorem rep_scalar_cutoff_convolution_integrableOn {d : ℕ} {b T : ℝ}
    (h : ℝ × GKEK.Phase d → ℝ) (hh : Integrable h)
    (hhSupport : ∀ z ∈ Function.support h, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T}) :
    IntegrableOn (fun z => ∫ y, repG (GKEK.kolmogorovMul
      (GKEK.kolmogorovInv y) z) * h y ∂volume) A volume ∧
    ∫⁻ p, ‖repScalarCutoffIntegrand h A p‖ₑ ∂(volume.prod volume) ≤
      (∫⁻ z in {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ T - b},
        ‖repG z‖ₑ ∂volume) * ∫⁻ y, ‖h y‖ₑ ∂volume := by
  have hp := rep_scalar_cutoff_product_integrable h hh hhSupport A hA hAT
  have hpSwap := hp.1.swap
  have hconv := hpSwap.integral_prod_left
  have hEq : EqOn (fun z => ∫ y,
      repScalarCutoffIntegrand h A (y, z) ∂volume)
      (fun z => ∫ y, repG (GKEK.kolmogorovMul
        (GKEK.kolmogorovInv y) z) * h y ∂volume) A := by
    intro z hz
    apply integral_congr_ae
    filter_upwards with y
    simp [repScalarCutoffIntegrand, Set.indicator, hz]
  refine ⟨hconv.integrableOn.congr_fun hEq hA, ?_⟩
  simpa [repScalarCutoffIntegrand] using hp.2

/-- The integrability step in the proof of the whole-space retarded representation: retarded scalar,
vector, and measure convolutions have the stated local and finite-horizon integrability, section
integrability, zero-time, and `L¹` bounds. -/
theorem retardedConvolutionIntegrability {d : ℕ} (b T : ℝ)
    (h : ℝ × GKEK.Phase d → ℝ)
    (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m]
    (hh : Integrable h) (hF : Integrable F)
    (hhSupport : ∀ z ∈ Function.support h, b ≤ z.1)
    (hFSupport : ∀ z ∈ Function.support F, b ≤ z.1)
    (hmSupport : ∀ z ∈ m.support, b ≤ z.1)
    (A : Set (ℝ × GKEK.Phase d)) (hA : MeasurableSet A)
    (hAT : A ⊆ {z | z.1 ≤ T}) :
    let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      z.1 • GKEK.gradQ G z + GKEK.gradP G z
    let band : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1 ∧ z.1 ≤ T - b}
    LocallyIntegrableOn (fun z => ∫ z',
      G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) A volume ∧
    LocallyIntegrableOn (fun z => ∫ z', inner ℝ
      (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume) A volume ∧
    LocallyIntegrableOn (fun z => ∫ z',
      G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) A volume ∧
    IntegrableOn (fun z => ∫ z',
      G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) A volume ∧
    IntegrableOn (fun z => ∫ z', inner ℝ
      (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume) A volume ∧
    IntegrableOn (fun z => ∫ z',
      G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) A volume ∧
    IntegrableOn (fun z => |G z|) band volume ∧
    IntegrableOn (fun z => ‖k₁ z‖) band volume ∧
    (∀ᵐ z ∂volume,
      Integrable (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z') volume ∧
      Integrable (fun z' => inner ℝ
        (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z')) volume ∧
      Integrable (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) m) ∧
    (T ≤ b →
      (∀ z ∈ A, (∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z'
        ∂volume) = 0) ∧
      (∀ z ∈ A, (∫ z', inner ℝ
        (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume) = 0) ∧
      (∀ z ∈ A, (∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) = 0)) ∧
    (b < T →
      (∫ z in A, |∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z'
        ∂volume| ∂volume ≤ (∫ z in band, |G z| ∂volume) * ∫ z', |h z'| ∂volume) ∧
      (∫ z in A, |∫ z', inner ℝ
        (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume|
        ∂volume ≤ (∫ z in band, ‖k₁ z‖ ∂volume) * ∫ z', ‖F z'‖ ∂volume) ∧
      (∫ z in A, |∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m|
        ∂volume ≤ (∫ z in band, |G z| ∂volume) * (m Set.univ).toReal)) := by
  dsimp only
  have hs := rep_scalar_cutoff_convolution_integrableOn h hh hhSupport A hA hAT
  have hv := rep_vector_cutoff_convolution_integrableOn F hF hFSupport A hA hAT
  have hm := rep_measure_cutoff_convolution_integrableOn m hmSupport A hA hAT
  have hsections := rep_scalar_convolution_sections h hh hhSupport
  have hvsections := rep_vector_convolution_sections F hF hFSupport
  have hmsections := rep_measure_convolution_sections m hmSupport
  refine ⟨hs.1.locallyIntegrableOn, ?_⟩
  refine ⟨hv.1.locallyIntegrableOn, ?_⟩
  refine ⟨hm.1.locallyIntegrableOn, ?_⟩
  refine ⟨hs.1, ?_⟩
  refine ⟨hv.1, ?_⟩
  refine ⟨hm.1, ?_⟩
  refine ⟨repG_band_integrable (d := d) (c := T - b), ?_⟩
  refine ⟨repK₁_band_integrable (d := d) (c := T - b), ?_⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hsections, hvsections, hmsections] with z hz hvz hmz
    exact ⟨hz, hvz, hmz⟩
  · refine ⟨?_, ?_⟩
    · intro hTb
      refine ⟨?_, ?_⟩
      · intro z hz
        exact rep_scalar_convolution_zero h hhSupport (hAT hz) hTb
      · refine ⟨?_, ?_⟩
        · intro z hz
          exact rep_vector_convolution_zero F hFSupport (hAT hz) hTb
        · intro z hz
          exact rep_measure_convolution_zero m hmSupport (hAT hz) hTb
    · intro hbT
      refine ⟨?_, ?_⟩
      · exact rep_scalar_cutoff_convolution_bound h hh hhSupport A hA hAT
      · refine ⟨?_, ?_⟩
        · exact rep_vector_cutoff_convolution_bound F hF hFSupport A hA hAT
        · exact rep_measure_cutoff_convolution_bound m hmSupport A hA hAT

/-- The integrability step in the proof of the whole-space retarded representation: the retarded
scalar kernel is integrable on every finite positive time band. -/
theorem retardedKernelBandIntegrable {d : ℕ} {c : ℝ} :
    IntegrableOn (fun z : ℝ × GKEK.Phase d =>
      |retardedKernel z.1 z.2|) {z | 0 < z.1 ∧ z.1 ≤ c} volume := by
  exact repG_band_integrable

/-- The integrability step in the proof of the whole-space retarded representation: the first
derivative kernel is integrable on every finite positive time band. -/
theorem retardedVectorKernelBandIntegrable {d : ℕ} {c : ℝ} :
    IntegrableOn (fun z : ℝ × GKEK.Phase d =>
      ‖z.1 • GKEK.gradQ (fun w => retardedKernel w.1 w.2) z +
        GKEK.gradP (fun w => retardedKernel w.1 w.2) z‖)
      {z | 0 < z.1 ∧ z.1 ≤ c} volume := by
  exact repK₁_band_integrable

end GKEK.Internal.Regularity

end
