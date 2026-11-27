/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqK1
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integrability of the truncated kinetic kernel at the threshold -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private instance instKrPropLpKernelThresholdTimePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r z => norm_smul_le r z)

private instance instKrPropLpKernelThresholdTimePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem retardedKernel_contDiffOn_pos {d : ℕ} :
    ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2)
      {z | 0 < z.1} := by
  let U : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let qPhase : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    (ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp e.toContinuousLinearMap
  let pPhase : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp e.toContinuousLinearMap
  let snd : ℝ × GKEK.Phase d →L[ℝ] GKEK.Phase d :=
    ContinuousLinearMap.snd ℝ ℝ (GKEK.Phase d)
  let qSpace := qPhase.comp snd
  let pSpace := pPhase.comp snd
  let t : ℝ × GKEK.Phase d → ℝ := fun z => z.1
  let a : ℝ × GKEK.Phase d → ℝ := fun z => 3 / (4 * Real.pi ^ 2 * t z ^ 4)
  let w : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => qSpace z - (t z / 2) • pSpace z
  let v : ℝ × GKEK.Phase d → GKEK.Pos d := pSpace
  let b : ℝ × GKEK.Phase d → ℝ :=
    fun z => 3 * ‖w z‖ ^ 2 / t z ^ 3 + ‖v z‖ ^ 2 / (4 * t z)
  have ht : ContDiff ℝ ∞ t := by fun_prop
  have hq : ContDiff ℝ ∞ qSpace := by fun_prop
  have hp : ContDiff ℝ ∞ pSpace := by fun_prop
  have hw : ContDiff ℝ ∞ w := by fun_prop
  have hv : ContDiff ℝ ∞ v := hp
  have hpos : ∀ z ∈ U, 0 < t z := by intro z hz; exact hz
  have hden3 : ∀ z ∈ U, t z ^ 3 ≠ 0 := by
    intro z hz
    exact pow_ne_zero 3 (ne_of_gt (hpos z hz))
  have ht3 : ContDiffOn ℝ ∞ (fun z => t z ^ 3) U := by fun_prop
  have hden1 : ∀ z ∈ U, (4 : ℝ) * t z ≠ 0 := by
    intro z hz
    exact mul_ne_zero (by norm_num) (ne_of_gt (hpos z hz))
  have hden4 : ∀ z ∈ U, (4 : ℝ) * Real.pi ^ 2 * t z ^ 4 ≠ 0 := by
    intro z hz
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_pos.ne'))
      (pow_ne_zero 4 (ne_of_gt (hpos z hz)))
  have ha : ContDiffOn ℝ ∞ a U := by
    dsimp [a]
    exact contDiffOn_const.fun_div (by fun_prop) hden4
  have ha0 : ∀ z ∈ U, a z ≠ 0 := by
    intro z hz
    exact div_ne_zero (by norm_num) (hden4 z hz)
  have hpow : ContDiffOn ℝ ∞ (fun z => a z ^ ((d : ℝ) / 2)) U :=
    ha.rpow_const_of_ne ha0
  have hwsq : ContDiff ℝ ∞ (fun z => ‖w z‖ ^ 2) := hw.norm_sq ℝ
  have hvsq : ContDiff ℝ ∞ (fun z => ‖v z‖ ^ 2) := hv.norm_sq ℝ
  have h4t : ContDiff ℝ ∞ (fun z => (4 : ℝ) * t z) := by fun_prop
  have hb : ContDiffOn ℝ ∞ b U := by
    dsimp [b]
    exact (((contDiffOn_const.mul hwsq.contDiffOn).div ht3 hden3).add
      (hvsq.contDiffOn.div h4t.contDiffOn hden1))
  have hexp : ContDiffOn ℝ ∞ (fun z => Real.exp (-b z)) U := by fun_prop
  have hformula : ∀ z ∈ U,
      retardedKernel z.1 z.2 = a z ^ ((d : ℝ) / 2) * Real.exp (-b z) := by
    intro z hz
    change 0 < z.1 at hz
    rw [retardedKernel, ite_eq_left hz]
    have hqSpace : qSpace z = z.2.q := rfl
    have hpSpace : pSpace z = z.2.p := rfl
    dsimp [a, b, w, v, t]
    rw [← hqSpace, ← hpSpace]
  refine (hpow.mul hexp).congr ?_
  intro z hz
  exact hformula z hz

private noncomputable def kernelG {d : ℕ} : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2

private noncomputable def kernelK1 {d : ℕ} : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
  z.1 • GKEK.gradQ (kernelG (d := d)) z + GKEK.gradP (kernelG (d := d)) z

private def phasePairLinear {d : ℕ} (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private def phaseQInjection {d : ℕ} : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  phasePairLinear (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d) 0

private def phasePInjection {d : ℕ} : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  phasePairLinear 0 (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d)

private theorem phase_mk_add {d : ℕ} (x₁ x₂ y₁ y₂ : GKEK.Pos d) :
    GKEK.Phase.mk (x₁ + x₂) (y₁ + y₂) =
      GKEK.Phase.mk x₁ y₁ + GKEK.Phase.mk x₂ y₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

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

private theorem gradientCoordinate_eq_fderiv {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left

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

private theorem gradQ_joint_fderiv {d : ℕ}
    (G : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hG : DifferentiableAt ℝ G z) :
    GKEK.gradQ G z i = fderiv ℝ G z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
  let qL : GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod phaseQInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk 0 z.2.p)
  have hmap : ∀ x : GKEK.Pos d, qL x + a = (z.1, GKEK.Phase.mk x z.2.p) := by
    intro x
    ext
    · simp [qL, a]
    · change phaseQInjection x + GKEK.Phase.mk 0 z.2.p = _
      exact phaseQInjection_add x z.2.p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : qL z.2.q + a = z := by rw [hmap, hphase]
  have hG' : DifferentiableAt ℝ G (qL z.2.q + a) := by rw [hpoint]; exact hG
  have hslice : (fun x : GKEK.Pos d => G (z.1, GKEK.Phase.mk x z.2.p)) =
      fun x => G (qL x + a) := by
    funext x
    rw [hmap]
  have hderiv := fderiv_affine_comp_apply G qL a z.2.q
    (EuclideanSpace.single i 1) hG'
  unfold GKEK.gradQ
  rw [gradientCoordinate_eq_fderiv, hslice, hderiv, hpoint]
  have hqL : qL (EuclideanSpace.single i 1) =
      (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    change (0, WithLp.toLp 2 (EuclideanSpace.single i 1, 0)) = _
    rfl
  rw [hqL]

private theorem gradP_joint_fderiv {d : ℕ}
    (G : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hG : DifferentiableAt ℝ G z) :
    GKEK.gradP G z i = fderiv ℝ G z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let pL : GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod phasePInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap : ∀ x : GKEK.Pos d, pL x + a = (z.1, GKEK.Phase.mk z.2.q x) := by
    intro x
    ext
    · simp [pL, a]
    · change phasePInjection x + GKEK.Phase.mk z.2.q 0 = _
      exact phasePInjection_add z.2.q x
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : pL z.2.p + a = z := by rw [hmap, hphase]
  have hG' : DifferentiableAt ℝ G (pL z.2.p + a) := by rw [hpoint]; exact hG
  have hslice : (fun x : GKEK.Pos d => G (z.1, GKEK.Phase.mk z.2.q x)) =
      fun x => G (pL x + a) := by
    funext x
    rw [hmap]
  have hderiv := fderiv_affine_comp_apply G pL a z.2.p
    (EuclideanSpace.single i 1) hG'
  unfold GKEK.gradP
  rw [gradientCoordinate_eq_fderiv, hslice, hderiv, hpoint]
  have hpL : pL (EuclideanSpace.single i 1) =
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    change (0, WithLp.toLp 2 (0, EuclideanSpace.single i 1)) = _
    rfl
  rw [hpL]

set_option maxHeartbeats 400000 in
-- The derivative map needs the full joint Fréchet derivative across all phase coordinates.
set_option synthInstance.maxHeartbeats 100000 in
private theorem kernelK1_continuousOn_pos {d : ℕ} :
    ContinuousOn (kernelK1 (d := d)) {z | 0 < z.1} := by
  let U : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_lt continuous_const continuous_fst
  have hG : ContDiffOn ℝ ∞ (kernelG (d := d)) U := by
    exact retardedKernel_contDiffOn_pos
  have hGdiff : ∀ z ∈ U, DifferentiableAt ℝ (kernelG (d := d)) z := by
    intro z hz
    exact (hG.contDiffAt (hUopen.mem_nhds hz)).differentiableAt (by norm_num)
  have hfdWithin : ContinuousOn (fderivWithin ℝ (kernelG (d := d)) U) U :=
    hG.continuousOn_fderivWithin hUopen.uniqueDiffOn (by norm_num)
  have hfd : ContinuousOn (fderiv ℝ (kernelG (d := d))) U :=
    hfdWithin.congr (fun z hz =>
      (fderivWithin_eq_fderiv (hUopen.uniqueDiffWithinAt hz) (hGdiff z hz)).symm)
  have hcoord : ∀ i : Fin d, ContinuousOn
      (fun z : ℝ × GKEK.Phase d =>
        z.1 * fderiv ℝ (kernelG (d := d)) z
          (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) +
        fderiv ℝ (kernelG (d := d)) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) U := by
    intro i
    let vq : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun _ =>
      (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
    let vp : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun _ =>
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    have hvq : ContinuousOn vq U := continuousOn_const
    have hvp : ContinuousOn vp U := continuousOn_const
    have hq : ContinuousOn (fun z => fderiv ℝ (kernelG (d := d)) z (vq z)) U :=
      hfd.clm_apply hvq
    have hp : ContinuousOn (fun z => fderiv ℝ (kernelG (d := d)) z (vp z)) U :=
      hfd.clm_apply hvp
    have ht : ContinuousOn (fun z : ℝ × GKEK.Phase d => z.1) U :=
      continuous_fst.continuousOn
    exact (ht.mul hq).add hp
  have hc : ContinuousOn (fun z : ℝ × GKEK.Phase d => fun i : Fin d =>
      z.1 * fderiv ℝ (kernelG (d := d)) z
        (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) +
      fderiv ℝ (kernelG (d := d)) z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) U :=
    continuousOn_pi.2 hcoord
  have hcoordEq : ∀ z ∈ U, ∀ i : Fin d,
      kernelK1 (d := d) z i =
        z.1 * fderiv ℝ (kernelG (d := d)) z
          (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) +
        fderiv ℝ (kernelG (d := d)) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    intro z hz i
    simp only [kernelK1]
    change z.1 * GKEK.gradQ (kernelG (d := d)) z i +
      GKEK.gradP (kernelG (d := d)) z i = _
    rw [gradQ_joint_fderiv _ _ i (hGdiff z hz), gradP_joint_fderiv _ _ i (hGdiff z hz)]
  have htoLp : ContinuousOn
      (fun z : ℝ × GKEK.Phase d =>
        WithLp.toLp 2 (fun i : Fin d =>
          z.1 * fderiv ℝ (kernelG (d := d)) z
              (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) +
            fderiv ℝ (kernelG (d := d)) z
              (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))) U :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_continuousOn hc
  have hEqOn : Set.EqOn (kernelK1 (d := d)) (fun z =>
      WithLp.toLp 2 (fun i : Fin d =>
        z.1 * fderiv ℝ (kernelG (d := d)) z
            (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) +
          fderiv ℝ (kernelG (d := d)) z
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))) U := by
    intro z hz
    apply WithLp.ofLp_injective
    funext i
    exact hcoordEq z hz i
  exact htoLp.congr hEqOn

private theorem kernelK1_measurable {d : ℕ} : Measurable (kernelK1 (d := d)) := by
  classical
  let U : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_lt continuous_const continuous_fst
  have hzero : ∀ z, z ∉ U → kernelK1 (d := d) z = 0 := by
    intro z hz
    have ht : ¬ 0 < z.1 := hz
    simp [kernelK1, GKEK.gradQ, GKEK.gradP, kernelG, retardedKernel, ht]
  have hpw : U.piecewise (kernelK1 (d := d)) 0 = kernelK1 (d := d) := by
    funext z
    by_cases hz : z ∈ U
    · simp [hz]
    · simp [hz, hzero z hz]
  rw [← hpw]
  exact (kernelK1_continuousOn_pos (d := d)).measurable_piecewise
    continuousOn_const hUopen.measurableSet

private theorem kernelG_continuousOn_pos {d : ℕ} :
    ContinuousOn (kernelG (d := d)) {z | 0 < z.1} :=
  retardedKernel_contDiffOn_pos.continuousOn

private theorem kernelG_measurable {d : ℕ} : Measurable (kernelG (d := d)) := by
  classical
  let U : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_lt continuous_const continuous_fst
  have hpw : U.piecewise (kernelG (d := d)) 0 = kernelG (d := d) := by
    funext z
    by_cases hz : z ∈ U
    · simp [hz]
    · have ht : ¬ 0 < z.1 := hz
      simp [hz, kernelG, retardedKernel, ht]
  rw [← hpw]
  exact kernelG_continuousOn_pos.measurable_piecewise continuousOn_const hUopen.measurableSet

private def kernelStrip {d : ℕ} (τ₀ : ℝ) : Set (ℝ × GKEK.Phase d) :=
  {z | 0 < z.1 ∧ z.1 ≤ τ₀}

private theorem kernelStrip_measurableSet {d : ℕ} (τ₀ : ℝ) :
    MeasurableSet (kernelStrip (d := d) τ₀) := by
  exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
    (isClosed_le continuous_fst continuous_const).measurableSet

private theorem truncatedKernelG_measurable {d : ℕ} (τ₀ : ℝ) :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      if 0 < z.1 ∧ z.1 ≤ τ₀ then |kernelG z| else 0) := by
  let instKrPropLpKernelThresholdGStripDecidable :
      DecidablePred (fun z : ℝ × GKEK.Phase d => 0 < z.1 ∧ z.1 ≤ τ₀) :=
    fun z => inferInstance
  have hs : MeasurableSet {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ τ₀} := by
    simpa [kernelStrip] using kernelStrip_measurableSet (d := d) τ₀
  have hm := @Measurable.ite (ℝ × GKEK.Phase d) ℝ
    (fun z => |kernelG z|) (fun _ => 0) _ _
    (fun z => 0 < z.1 ∧ z.1 ≤ τ₀) instKrPropLpKernelThresholdGStripDecidable hs
    (kernelG_measurable.abs : Measurable (fun z : ℝ × GKEK.Phase d => |kernelG z|))
    (measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)))
  exact hm

private theorem truncatedKernelK1_measurable {d : ℕ} (τ₀ : ℝ) :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      if 0 < z.1 ∧ z.1 ≤ τ₀ then ‖kernelK1 z‖ else 0) := by
  let instKrPropLpKernelThresholdK1StripDecidable :
      DecidablePred (fun z : ℝ × GKEK.Phase d => 0 < z.1 ∧ z.1 ≤ τ₀) :=
    fun z => inferInstance
  have hs : MeasurableSet {z : ℝ × GKEK.Phase d | 0 < z.1 ∧ z.1 ≤ τ₀} := by
    simpa [kernelStrip] using kernelStrip_measurableSet (d := d) τ₀
  have hm := @Measurable.ite (ℝ × GKEK.Phase d) ℝ
    (fun z => ‖kernelK1 z‖) (fun _ => 0) _ _
    (fun z => 0 < z.1 ∧ z.1 ≤ τ₀) instKrPropLpKernelThresholdK1StripDecidable hs
    (kernelK1_measurable.norm : Measurable (fun z : ℝ × GKEK.Phase d => ‖kernelK1 z‖))
    (measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)))
  exact hm

private theorem eLpNorm_toReal_rpow_eq_lintegral {α E : Type*} [MeasurableSpace α]
    [ENorm E] [TopologicalSpace E] {μ : Measure α} {f : α → E} {q : ℝ}
    (hq : 0 < q) (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q =
      (∫⁻ x, ‖f x‖ₑ ^ q ∂μ).toReal := by
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hptoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf, hptoReal]
  have hcast : ((∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q)).toReal =
      (∫⁻ x, ‖f x‖ₑ ^ q ∂μ).toReal ^ (1 / q) :=
    (ENNReal.toReal_rpow _ _).symm
  rw [hcast]
  rw [← Real.rpow_mul (ENNReal.toReal_nonneg) (1 / q) q]
  simp [hq.ne']

private theorem memLp_and_power_le_of_lintegral_le {α E : Type*} [MeasurableSpace α]
    [ENorm E] [TopologicalSpace E] {μ : Measure α} {f : α → E} {q B : ℝ}
    (hq : 0 < q) (hB : 0 ≤ B) (hf : AEStronglyMeasurable f μ)
    (hbound : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal B) :
    MemLp f (ENNReal.ofReal q) μ ∧ (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤ B := by
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hIlt : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) < ⊤ :=
    lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  have hnorm : eLpNorm f (ENNReal.ofReal q) μ < ⊤ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hptop hf).mpr (by
      simpa [ENNReal.toReal_ofReal hq.le] using hIlt)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  refine ⟨memLp_iff.mpr hnorm, ?_⟩
  rw [eLpNorm_toReal_rpow_eq_lintegral hq hf]
  simpa [ENNReal.toReal_ofReal hB] using hreal

private theorem weightedSlice_lintegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {k : α → ℝ} {r γ β C T D : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hC : 0 ≤ C)
    (hrel : (γ - β) * r = D)
    (hk : AEStronglyMeasurable k μ) (hk0 : ∀ x, 0 ≤ k x)
    (hfinite : eLpNorm k (ENNReal.ofReal r) μ < ⊤)
    (hbound : (eLpNorm k (ENNReal.ofReal r) μ).toReal ≤
      C * Real.rpow T (-β)) :
    ∫⁻ x, ENNReal.ofReal ((Real.rpow T γ * k x) ^ r) ∂μ ≤
      ENNReal.ofReal (C ^ r * Real.rpow T D) := by
  let c : ℝ := Real.rpow T γ
  have hc : 0 < c := Real.rpow_pos_of_pos hT γ
  have hc0 : 0 ≤ c := hc.le
  let g : α → ℝ := fun x => c * k x
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg hc0 (hk0 x)
  have hg : AEStronglyMeasurable g μ := by
    change AEStronglyMeasurable (c • k) μ
    exact hk.const_smul c
  have hnorm : eLpNorm g (ENNReal.ofReal r) μ =
      ENNReal.ofReal c * eLpNorm k (ENNReal.ofReal r) μ := by
    change eLpNorm (c • k) (ENNReal.ofReal r) μ = _
    rw [eLpNorm_const_smul]
    simp [Real.eNorm_eq_ofReal hc0]
  have hnormReal : (eLpNorm g (ENNReal.ofReal r) μ).toReal ≤
      C * Real.rpow T (γ - β) := by
    rw [hnorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0]
    calc
      c * (eLpNorm k (ENNReal.ofReal r) μ).toReal ≤
          c * (C * Real.rpow T (-β)) := mul_le_mul_of_nonneg_left hbound hc0
      _ = C * Real.rpow T (γ - β) := by
        dsimp [c]
        calc
          Real.rpow T γ * (C * Real.rpow T (-β)) =
              C * (Real.rpow T γ * Real.rpow T (-β)) := by ring
          _ = C * Real.rpow T (γ - β) := by
            have hpow : Real.rpow T γ * Real.rpow T (-β) =
                Real.rpow T (γ - β) := by
              simpa [sub_eq_add_neg] using (Real.rpow_add hT γ (-β)).symm
            rw [hpow]
  have hpow := eLpNorm_toReal_rpow_eq_lintegral hr hg
  have hnonneg : 0 ≤ (eLpNorm g (ENNReal.ofReal r) μ).toReal := ENNReal.toReal_nonneg
  have hpowerBound : (eLpNorm g (ENNReal.ofReal r) μ).toReal ^ r ≤
      C ^ r * Real.rpow T D := by
    calc
      (eLpNorm g (ENNReal.ofReal r) μ).toReal ^ r ≤
          (C * Real.rpow T (γ - β)) ^ r :=
            Real.rpow_le_rpow hnonneg hnormReal hr.le
      _ = C ^ r * Real.rpow T D := by
        have hmul : (C * Real.rpow T (γ - β)) ^ r =
            C ^ r * (Real.rpow T (γ - β)) ^ r :=
          Real.mul_rpow hC (Real.rpow_nonneg hT.le _)
        have hpowT : (Real.rpow T (γ - β)) ^ r =
            Real.rpow T ((γ - β) * r) :=
          (Real.rpow_mul hT.le (γ - β) r).symm
        rw [hmul]
        rw [hpowT, hrel]
  have hintegrand : (fun x : α => ENNReal.ofReal (g x ^ r)) =
      fun x => ‖g x‖ₑ ^ r := by
    funext x
    rw [Real.eNorm_eq_ofReal (hg0 x), ENNReal.ofReal_rpow_of_nonneg (hg0 x) hr.le]
  have hfiniteG : eLpNorm g (ENNReal.ofReal r) μ < ⊤ := by
    rw [hnorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite
  have hfiniteI' : (∫⁻ x, ‖g x‖ₑ ^ (ENNReal.ofReal r).toReal ∂μ) < ⊤ := by
    exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      ((ENNReal.ofReal_pos.mpr hr).ne') ENNReal.ofReal_ne_top hg).mp hfiniteG
  have hfiniteI : (∫⁻ x, ‖g x‖ₑ ^ r ∂μ) < ⊤ := by
    simpa [ENNReal.toReal_ofReal hr.le] using hfiniteI'
  have hIbound : (∫⁻ x, ‖g x‖ₑ ^ r ∂μ) ≤ ENNReal.ofReal (C ^ r * Real.rpow T D) := by
    calc
      (∫⁻ x, ‖g x‖ₑ ^ r ∂μ) =
          ENNReal.ofReal ((eLpNorm g (ENNReal.ofReal r) μ).toReal ^ r) := by
            rw [← ENNReal.ofReal_toReal hfiniteI.ne, hpow]
      _ ≤ ENNReal.ofReal (C ^ r * Real.rpow T D) :=
            ENNReal.ofReal_le_ofReal hpowerBound
  rw [show (fun x : α => ENNReal.ofReal ((Real.rpow T γ * k x) ^ r)) =
      fun x => ENNReal.ofReal (g x ^ r) by
        funext x
        rfl, hintegrand]
  exact hIbound

private theorem kernelG_slice_scaling {d : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 < t →
      eLpNorm (fun y : GKEK.Phase d => |kernelG (d := d) (t, y)|)
        (ENNReal.ofReal r) volume < ⊤ ∧
      (eLpNorm (fun y : GKEK.Phase d => |kernelG (d := d) (t, y)|)
        (ENNReal.ofReal r) volume).toReal =
        c * Real.rpow t (-(2 * (d : ℝ) * (1 - 1 / r))) := by
  let ix : Fin 0 → Fin d := Fin.elim0
  let isX : Fin 0 → Bool := Fin.elim0
  rcases kernelDerivativeNormScaling (d := d) 0 ix isX r hr with ⟨c, hc, hscale⟩
  refine ⟨c, hc, ?_⟩
  intro t ht
  simpa [ix, isX, kernelG, Fin.elim0] using hscale t ht

private theorem kernelK1_slice_bound {d : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      eLpNorm (fun y : GKEK.Phase d => ‖kernelK1 (d := d) (t, y)‖)
        (ENNReal.ofReal r) volume < ⊤ ∧
      (eLpNorm (fun y : GKEK.Phase d => ‖kernelK1 (d := d) (t, y)‖)
        (ENNReal.ofReal r) volume).toReal ≤
        C * Real.rpow t (-(1 / 2 + 2 * (d : ℝ) * (1 - 1 / r))) := by
  rcases derivativeKernelBounds (d := d) with ⟨C, hC, hbounds⟩
  rcases hbounds r hr with ⟨Cr, hCr, htime⟩
  refine ⟨Cr, hCr, ?_⟩
  intro t ht
  have h := htime t ht
  have hvecFinite : eLpNorm (fun y : GKEK.Phase d => kernelK1 (d := d) (t, y))
      (ENNReal.ofReal r) volume < ⊤ := by
    change eLpNorm (fun y : GKEK.Phase d =>
      t • GKEK.gradQ (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2) (t, y) +
        GKEK.gradP (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2) (t, y))
      (ENNReal.ofReal r) volume < ⊤
    exact h.1
  have hvecMeas : AEStronglyMeasurable
      (fun y : GKEK.Phase d => kernelK1 (d := d) (t, y)) volume :=
    aestronglyMeasurable_of_eLpNorm_ne_top hvecFinite.ne
  have hnorm : eLpNorm (fun y : GKEK.Phase d => ‖kernelK1 (d := d) (t, y)‖)
      (ENNReal.ofReal r) volume =
      eLpNorm (fun y : GKEK.Phase d => kernelK1 (d := d) (t, y))
        (ENNReal.ofReal r) volume := by
    exact eLpNorm_norm _ hvecMeas
  constructor
  · rw [hnorm]
    exact hvecFinite
  · rw [hnorm]
    change (eLpNorm (fun y : GKEK.Phase d =>
      t • GKEK.gradQ (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2) (t, y) +
        GKEK.gradP (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2) (t, y))
      (ENNReal.ofReal r) volume).toReal ≤ _
    exact h.2.1

private theorem rpow_interpolation {s q r : ℝ}
    (hs : 0 ≤ s) (hq : 1 ≤ q) (hqr : q ≤ r) :
    s ^ q ≤ s + s ^ r := by
  rcases eq_or_lt_of_le hs with rfl | hspos
  · have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hrpos : 0 < r := lt_of_lt_of_le hqpos hqr
    simp [Real.zero_rpow, hqpos.ne', hrpos.ne']
  by_cases hs1 : s ≤ 1
  · calc
      s ^ q ≤ s ^ 1 := Real.rpow_le_rpow_of_exponent_ge hspos hs1 hq
      _ = s := Real.rpow_one _
      _ ≤ s + s ^ r := le_add_of_nonneg_right (Real.rpow_nonneg hs r)
  · have hsge : 1 ≤ s := le_of_not_ge hs1
    calc
      s ^ q ≤ s ^ r := Real.rpow_le_rpow_of_exponent_le hsge hqr
      _ ≤ s + s ^ r := le_add_of_nonneg_left hs

private theorem interpolateSlice_lintegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {q r M₁ Mᵣ : ℝ}
    (hq : 1 ≤ q) (hqr : q ≤ r) (hM₁ : 0 ≤ M₁) (hMᵣ : 0 ≤ Mᵣ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (h₁ : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal M₁)
    (hᵣ : ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ ≤ ENNReal.ofReal Mᵣ) :
    ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ ≤ ENNReal.ofReal (M₁ + Mᵣ) := by
  have hpoint : ∀ x, ENNReal.ofReal (f x ^ q) ≤
      ENNReal.ofReal (f x) + ENNReal.ofReal (f x ^ r) := by
    intro x
    rw [← ENNReal.ofReal_add (hf0 x) (Real.rpow_nonneg (hf0 x) r)]
    exact ENNReal.ofReal_le_ofReal (rpow_interpolation (hf0 x) hq hqr)
  calc
    ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (f x) + ENNReal.ofReal (f x ^ r) ∂μ :=
          lintegral_mono hpoint
    _ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ) +
          (∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ) := by
            exact lintegral_add_left (ENNReal.measurable_ofReal.comp hf) _
    _ ≤ ENNReal.ofReal M₁ + ENNReal.ofReal Mᵣ := add_le_add h₁ hᵣ
    _ = ENNReal.ofReal (M₁ + Mᵣ) := (ENNReal.ofReal_add hM₁ hMᵣ).symm

private theorem unweightSlice_lintegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {q γ D M T : ℝ}
    (hT : 0 < T) (hf0 : ∀ x, 0 ≤ f x)
    (hmeasure : Measurable (fun x => ENNReal.ofReal (f x ^ q)))
    (hweighted : ∫⁻ x, ENNReal.ofReal ((Real.rpow T γ * f x) ^ q) ∂μ ≤
      ENNReal.ofReal (M * Real.rpow T D)) :
    ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ ≤
      ENNReal.ofReal (M * Real.rpow T (D - γ * q)) := by
  let c : ℝ := Real.rpow T γ
  let A : ℝ≥0∞ := ENNReal.ofReal (c ^ q)
  have hc : 0 < c := Real.rpow_pos_of_pos hT γ
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc q)).ne'
  have hATop : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hscale :
      (∫⁻ x, ENNReal.ofReal ((c * f x) ^ q) ∂μ) =
        A * (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ) := by
    calc
      (∫⁻ x, ENNReal.ofReal ((c * f x) ^ q) ∂μ) =
          ∫⁻ x, A * ENNReal.ofReal (f x ^ q) ∂μ := by
            apply lintegral_congr
            intro x
            rw [Real.mul_rpow hc.le (hf0 x), ENNReal.ofReal_mul (Real.rpow_nonneg hc.le q)]
      _ = A * (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ) :=
          lintegral_const_mul A hmeasure
  have hI : (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ) ≤
      ENNReal.ofReal (M * Real.rpow T D) / A := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl hATop)).2
    rw [mul_comm, ← hscale]
    exact hweighted
  have hdiv : ENNReal.ofReal (M * Real.rpow T D) / A =
      ENNReal.ofReal (M * Real.rpow T (D - γ * q)) := by
    rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hc q)]
    congr 1
    dsimp [A, c]
    rw [(Real.rpow_mul hT.le γ q).symm]
    calc
      M * Real.rpow T D / Real.rpow T (γ * q) =
          M * (Real.rpow T D / Real.rpow T (γ * q)) := by ring
      _ = M * Real.rpow T (D - γ * q) :=
        congrArg (fun x : ℝ => M * x) (Real.rpow_sub hT D (γ * q)).symm
  rw [hdiv] at hI
  exact hI

private theorem interpolate_unweightSlice_lintegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {q r γ D M₁ Mᵣ T : ℝ}
    (hT : 0 < T) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hq : 1 ≤ q) (hqr : q ≤ r) (hM₁ : 0 ≤ M₁) (hMᵣ : 0 ≤ Mᵣ)
    (h₁ : ∫⁻ x, ENNReal.ofReal ((Real.rpow T γ * f x) ^ (1 : ℝ)) ∂μ ≤
      ENNReal.ofReal (M₁ * Real.rpow T D))
    (hᵣ : ∫⁻ x, ENNReal.ofReal ((Real.rpow T γ * f x) ^ r) ∂μ ≤
      ENNReal.ofReal (Mᵣ * Real.rpow T D)) :
    ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ ≤
      ENNReal.ofReal ((M₁ + Mᵣ) * Real.rpow T (D - γ * q)) := by
  let c : ℝ := Real.rpow T γ
  let g : α → ℝ := fun x => c * f x
  have hc : 0 < c := Real.rpow_pos_of_pos hT γ
  have hg : Measurable g := hf.const_mul c
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg hc.le (hf0 x)
  have hTD : 0 ≤ Real.rpow T D := (Real.rpow_pos_of_pos hT D).le
  have hM₁' : 0 ≤ M₁ * Real.rpow T D := mul_nonneg hM₁ hTD
  have hMᵣ' : 0 ≤ Mᵣ * Real.rpow T D := mul_nonneg hMᵣ hTD
  have hpow : Measurable (fun x => f x ^ q) :=
    (Real.continuous_rpow_const (by linarith [hq])).measurable.comp hf
  have hmeasure : Measurable (fun x => ENNReal.ofReal (f x ^ q)) :=
    ENNReal.measurable_ofReal.comp hpow
  have h₁' : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤
      ENNReal.ofReal (M₁ * Real.rpow T D) := by
    simpa [g, c, Real.rpow_one] using h₁
  have hᵣ' : ∫⁻ x, ENNReal.ofReal (g x ^ r) ∂μ ≤
      ENNReal.ofReal (Mᵣ * Real.rpow T D) := by
    simpa [g, c] using hᵣ
  have hinterp := interpolateSlice_lintegral_le hq hqr hM₁' hMᵣ' hg hg0 h₁' hᵣ'
  have hcombine : M₁ * Real.rpow T D + Mᵣ * Real.rpow T D =
      (M₁ + Mᵣ) * Real.rpow T D := by ring
  rw [hcombine] at hinterp
  exact unweightSlice_lintegral_le hT hf0 hmeasure hinterp

private theorem lintegral_rpow_Ioc_le {a T : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hT : 1 ≤ T) :
    (∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (-a)) ∂volume) ≤
      ENNReal.ofReal (T / (1 - a)) := by
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT
  have hexp : -1 < -a := by linarith
  have hInt : IntervalIntegrable (fun t : ℝ => t ^ (-a)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' hexp
  have hIntOn : IntegrableOn (fun t : ℝ => t ^ (-a)) (Set.Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mp hInt
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] fun t : ℝ => t ^ (-a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (le_of_lt ht.1) _
  have hformula : (∫ t in Set.Ioc (0 : ℝ) T, t ^ (-a) ∂volume) =
      T ^ (1 - a) / (1 - a) := by
    calc
      (∫ t in Set.Ioc (0 : ℝ) T, t ^ (-a) ∂volume) =
          ∫ t in (0 : ℝ)..T, t ^ (-a) :=
            (intervalIntegral.integral_of_le hT0).symm
      _ = (T ^ ((-a) + 1) - (0 : ℝ) ^ ((-a) + 1)) / ((-a) + 1) :=
        integral_rpow (a := 0) (b := T) (r := -a) (Or.inl hexp)
      _ = T ^ (1 - a) / (1 - a) := by
        rw [show (-a) + 1 = 1 - a by ring,
          Real.zero_rpow (by linarith : (1 - a) ≠ 0)]
        ring
  have hlin : (∫⁻ t in Set.Ioc (0 : ℝ) T,
      ENNReal.ofReal (t ^ (-a)) ∂volume) =
      ENNReal.ofReal (T ^ (1 - a) / (1 - a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hIntOn hnonneg, hformula]
  have hpow : T ^ (1 - a) ≤ T := by
    calc
      T ^ (1 - a) ≤ T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = T := Real.rpow_one _
  have hdiv : T ^ (1 - a) / (1 - a) ≤ T / (1 - a) :=
    div_le_div_of_nonneg_right hpow (by linarith)
  rw [hlin]
  exact ENNReal.ofReal_le_ofReal hdiv

private theorem integral_rpow_Ioc_eq {a T : ℝ} (ha1 : a < 1) (hT : 0 ≤ T) :
    (∫ t in Set.Ioc (0 : ℝ) T, t ^ (-a) ∂volume) =
      T ^ (1 - a) / (1 - a) := by
  have hexp : -1 < -a := by linarith
  calc
    (∫ t in Set.Ioc (0 : ℝ) T, t ^ (-a) ∂volume) =
        ∫ t in (0 : ℝ)..T, t ^ (-a) := (intervalIntegral.integral_of_le hT).symm
    _ = (T ^ ((-a) + 1) - (0 : ℝ) ^ ((-a) + 1)) / ((-a) + 1) :=
      integral_rpow (a := 0) (b := T) (r := -a) (Or.inl hexp)
    _ = T ^ (1 - a) / (1 - a) := by
      rw [show (-a) + 1 = 1 - a by ring,
        Real.zero_rpow (by linarith : (1 - a) ≠ 0)]
      ring

private theorem lintegral_mul_rpow_Ioc_le {a T M : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hT : 1 ≤ T) (hM : 0 ≤ M) :
    (∫⁻ t in Set.Ioc (0 : ℝ) T,
      ENNReal.ofReal (M * t ^ (-a)) ∂volume) ≤
      ENNReal.ofReal (M * T / (1 - a)) := by
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT
  have hexp : -1 < -a := by linarith
  have hInt : IntervalIntegrable (fun t : ℝ => t ^ (-a)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' hexp
  have hIntOn : IntegrableOn (fun t : ℝ => t ^ (-a)) (Set.Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mp hInt
  have hIntM : IntegrableOn (fun t : ℝ => M * t ^ (-a)) (Set.Ioc 0 T) volume := by
    change Integrable (fun t : ℝ => M * t ^ (-a)) (volume.restrict (Set.Ioc 0 T))
    change Integrable (fun t : ℝ => t ^ (-a)) (volume.restrict (Set.Ioc 0 T)) at hIntOn
    exact hIntOn.const_mul M
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)]
      fun t : ℝ => M * t ^ (-a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hM (Real.rpow_nonneg (le_of_lt ht.1) _)
  have hformula : (∫ t in Set.Ioc (0 : ℝ) T, M * t ^ (-a) ∂volume) =
      M * (T ^ (1 - a) / (1 - a)) := by
    calc
      (∫ t in Set.Ioc (0 : ℝ) T, M * t ^ (-a) ∂volume) =
          M * (∫ t in Set.Ioc (0 : ℝ) T, t ^ (-a) ∂volume) := by
            rw [integral_const_mul]
      _ = M * (T ^ (1 - a) / (1 - a)) := by
            rw [integral_rpow_Ioc_eq ha1 hT0]
  have hlin : (∫⁻ t in Set.Ioc (0 : ℝ) T,
      ENNReal.ofReal (M * t ^ (-a)) ∂volume) =
      ENNReal.ofReal (M * (T ^ (1 - a) / (1 - a))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hIntM hnonneg, hformula]
  have hpow : T ^ (1 - a) ≤ T := by
    calc
      T ^ (1 - a) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = T := Real.rpow_one _
  have hbound : M * (T ^ (1 - a) / (1 - a)) ≤ M * T / (1 - a) := by
    have hdiv := div_le_div_of_nonneg_right hpow (by linarith : 0 ≤ 1 - a)
    calc
      M * (T ^ (1 - a) / (1 - a)) ≤ M * (T / (1 - a)) := mul_le_mul_of_nonneg_left hdiv hM
      _ = M * T / (1 - a) := by ring
  rw [hlin]
  exact ENNReal.ofReal_le_ofReal hbound

private theorem lintegral_strip_power_of_slice {d : ℕ} {f : ℝ × GKEK.Phase d → ℝ}
    {q a M T : ℝ} (hT : 1 ≤ T) (hM : 0 ≤ M) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hf : Measurable (fun z => ENNReal.ofReal (f z ^ q)))
    (hslice : ∀ t : ℝ, 0 < t → t ≤ T →
      (∫⁻ y : GKEK.Phase d, ENNReal.ofReal (f (t, y) ^ q) ∂volume) ≤
        ENNReal.ofReal (M * t ^ (-a))) :
    (∫⁻ z : ℝ × GKEK.Phase d,
      if 0 < z.1 ∧ z.1 ≤ T then ENNReal.ofReal (f z ^ q) else 0 ∂volume) ≤
      ENNReal.ofReal (M * T / (1 - a)) := by
  classical
  let S : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1 ∧ z.1 ≤ T}
  let F : ℝ × GKEK.Phase d → ℝ≥0∞ :=
    S.indicator (fun z => ENNReal.ofReal (f z ^ q))
  have hS : MeasurableSet S := by
    dsimp [S]
    exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isClosed_le continuous_fst continuous_const).measurableSet
  have hF : Measurable F := hf.indicator hS
  have hF_eq : ∀ z, F z =
      (if 0 < z.1 ∧ z.1 ≤ T then ENNReal.ofReal (f z ^ q) else 0) := by
    intro z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ T <;> simp [F, S, hz]
  have hinner : ∀ t : ℝ,
      (∫⁻ y : GKEK.Phase d, F (t, y) ∂volume) ≤
        (Set.Ioc (0 : ℝ) T).indicator
          (fun t => ENNReal.ofReal (M * t ^ (-a))) t := by
    intro t
    by_cases ht : 0 < t ∧ t ≤ T
    · simpa [F, S, ht, Set.mem_Ioc] using hslice t ht.1 ht.2
    · simp [F, S, ht, Set.mem_Ioc]
  rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)]
  calc
    (∫⁻ z : ℝ × GKEK.Phase d,
      if 0 < z.1 ∧ z.1 ≤ T then ENNReal.ofReal (f z ^ q) else 0 ∂(volume.prod volume)) =
        ∫⁻ z : ℝ × GKEK.Phase d, F z ∂(volume.prod volume) := by
          apply lintegral_congr
          intro z
          exact (hF_eq z).symm
    _ =
        ∫⁻ t : ℝ, ∫⁻ y : GKEK.Phase d, F (t, y) ∂volume ∂volume :=
          lintegral_prod F hF.aemeasurable
    _ ≤ ∫⁻ t : ℝ,
        (Set.Ioc (0 : ℝ) T).indicator
          (fun t => ENNReal.ofReal (M * t ^ (-a))) t ∂volume :=
          lintegral_mono hinner
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) T,
        ENNReal.ofReal (M * t ^ (-a)) ∂volume :=
          lintegral_indicator measurableSet_Ioc _
    _ ≤ ENNReal.ofReal (M * T / (1 - a)) :=
          lintegral_mul_rpow_Ioc_le ha0 ha1 hT hM

private theorem kernelThreshold_q_range {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 2 ≤ p) (hpstar : p < 2 + 1 / (d : ℝ)) :
    let q : ℝ := (1 / 2 + 1 / p)⁻¹
    1 ≤ q ∧ q ≤ 1 + 1 / (4 * (d : ℝ) + 1) := by
  let q : ℝ := (1 / 2 + 1 / p)⁻¹
  let pstar : ℝ := 2 + 1 / (d : ℝ)
  let rstar : ℝ := 1 + 1 / (4 * (d : ℝ) + 1)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hpden : 0 < p + 2 := by linarith
  have hpstar0 : 0 < pstar := by dsimp [pstar]; positivity
  have hstarden : 0 < pstar + 2 := by linarith
  have hqform : q = 2 * p / (p + 2) := by
    dsimp [q]
    field_simp
  have hrform : rstar = 2 * pstar / (pstar + 2) := by
    dsimp [rstar, pstar]
    field_simp
    ring
  change 1 ≤ q ∧ q ≤ rstar
  constructor
  · rw [hqform]
    exact (le_div_iff₀ hpden).2 (by nlinarith [hp])
  · rw [hqform, hrform]
    apply (div_le_div_iff₀ hpden hstarden).2
    nlinarith [hpstar]

private theorem kernelThreshold_exponent_facts {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 2 ≤ p) (hpstar : p < 2 + 1 / (d : ℝ)) :
    let q : ℝ := (1 / 2 + 1 / p)⁻¹
    let aG : ℝ := 2 * (d : ℝ) * (q - 1)
    let aK : ℝ := q * (2 * (d : ℝ) + 1 / 2) - 2 * (d : ℝ)
    0 ≤ aG ∧ aG ≤ 1 / 2 ∧ 0 ≤ aK ∧ aK < 1 ∧
      1 - aK = 2 * (d : ℝ) * (2 + 1 / (d : ℝ) - p) / (p + 2) := by
  let q : ℝ := (1 / 2 + 1 / p)⁻¹
  let aG : ℝ := 2 * (d : ℝ) * (q - 1)
  let aK : ℝ := q * (2 * (d : ℝ) + 1 / 2) - 2 * (d : ℝ)
  let pstar : ℝ := 2 + 1 / (d : ℝ)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hpden : 0 < p + 2 := by linarith
  obtain ⟨hq, hqr⟩ := kernelThreshold_q_range hd hp hpstar
  have hqform : q = 2 * p / (p + 2) := by
    dsimp [q]
    field_simp
  have hidentity : 1 - aK = 2 * (d : ℝ) * (pstar - p) / (p + 2) := by
    dsimp [aK, pstar]
    rw [hqform]
    field_simp [ne_of_gt hdR]
    ring
  have hratio : 2 * (d : ℝ) / (4 * (d : ℝ) + 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (d : ℝ) + 1)).2
    nlinarith
  have haGlo : 0 ≤ aG := by dsimp [aG]; nlinarith [hq]
  have haGhi : aG ≤ 1 / 2 := by
    dsimp [aG]
    calc
      2 * (d : ℝ) * (q - 1) ≤
          2 * (d : ℝ) * (1 / (4 * (d : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith [hqr]) (by positivity)
      _ = 2 * (d : ℝ) / (4 * (d : ℝ) + 1) := by ring
      _ ≤ 1 / 2 := hratio
  have haKlo : 0 ≤ aK := by
    dsimp [aK]
    nlinarith [hq]
  have haKhi : aK < 1 := by
    have hpos : 0 < 1 - aK := by
      rw [hidentity]
      positivity
    linarith
  have hidentity' :
      1 - aK = 2 * (d : ℝ) * (2 + 1 / (d : ℝ) - p) / (p + 2) := by
    simpa [pstar] using hidentity
  change 0 ≤ aG ∧ aG ≤ 1 / 2 ∧ 0 ≤ aK ∧ aK < 1 ∧
    1 - aK = 2 * (d : ℝ) * (2 + 1 / (d : ℝ) - p) / (p + 2)
  exact ⟨haGlo, haGhi, haKlo, haKhi, hidentity'⟩

private theorem kernelG_slice_interpolation {d : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t →
      ∀ q : ℝ, 1 ≤ q → q ≤ r →
        (∫⁻ y : GKEK.Phase d,
          ENNReal.ofReal (|kernelG (d := d) (t, y)| ^ q) ∂volume) ≤
          ENNReal.ofReal (M * t ^ (2 * (d : ℝ) - 2 * (d : ℝ) * q)) := by
  obtain ⟨c₁, hc₁, hs₁⟩ := kernelG_slice_scaling (d := d) (r := 1) le_rfl
  obtain ⟨cᵣ, hcᵣ, hsᵣ⟩ := kernelG_slice_scaling (d := d) (r := r) hr
  let M : ℝ := c₁ + cᵣ ^ r
  let γ : ℝ := 2 * (d : ℝ)
  let β : ℝ := γ * (1 - 1 / r)
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hM : 0 ≤ M := add_nonneg hc₁ (Real.rpow_nonneg hcᵣ r)
  have hrel₁ : (γ - 0) * (1 : ℝ) = 2 * (d : ℝ) := by dsimp [γ]; ring
  have hrelᵣ : (γ - β) * r = 2 * (d : ℝ) := by
    dsimp [γ, β]
    field_simp [ne_of_gt hrpos]
    ring
  refine ⟨M, hM, ?_⟩
  intro t ht q hq hqr
  let f : GKEK.Phase d → ℝ := fun y => |kernelG (d := d) (t, y)|
  have hf : Measurable f := by
    exact (kernelG_measurable.abs).comp (Measurable.prodMk measurable_const measurable_id)
  have hf0 : ∀ y, 0 ≤ f y := fun y => abs_nonneg _
  have hs₁t := hs₁ t ht
  have hsᵣt := hsᵣ t ht
  have hbound₁ :
      (eLpNorm f (ENNReal.ofReal 1) volume).toReal ≤ c₁ * Real.rpow t 0 := by
    simpa [f] using hs₁t.2.le
  have hboundᵣ :
      (eLpNorm f (ENNReal.ofReal r) volume).toReal ≤ cᵣ * Real.rpow t (-β) := by
    exact le_of_eq (by simpa [f, β, γ] using hsᵣt.2)
  have hweighted₁ := weightedSlice_lintegral_le
    (μ := volume) (k := f) (r := 1) (γ := γ) (β := 0) (C := c₁) (T := t)
    one_pos ht hc₁ hrel₁ hf.aestronglyMeasurable hf0 hs₁t.1
    (by simpa using hbound₁)
  have hweightedᵣ := weightedSlice_lintegral_le
    (μ := volume) (k := f) (r := r) (γ := γ) (β := β) (C := cᵣ) (T := t)
    hrpos ht hcᵣ hrelᵣ hf.aestronglyMeasurable hf0 hsᵣt.1 hboundᵣ
  have hqbound := interpolate_unweightSlice_lintegral_le
    (μ := volume) (f := f) (q := q) (r := r) (γ := γ) (D := 2 * (d : ℝ))
    (M₁ := c₁) (Mᵣ := cᵣ ^ r) (T := t)
    ht hf hf0 hq hqr hc₁ (Real.rpow_nonneg hcᵣ r)
    (by simpa [Real.rpow_one] using hweighted₁)
    (by simpa using hweightedᵣ)
  simpa [M, f, γ] using hqbound

private theorem kernelK1_slice_interpolation {d : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t →
      ∀ q : ℝ, 1 ≤ q → q ≤ r →
        (∫⁻ y : GKEK.Phase d,
          ENNReal.ofReal (‖kernelK1 (d := d) (t, y)‖ ^ q) ∂volume) ≤
          ENNReal.ofReal (M * t ^ (2 * (d : ℝ) - (2 * (d : ℝ) + 1 / 2) * q)) := by
  obtain ⟨c₁, hc₁, hs₁⟩ := kernelK1_slice_bound (d := d) (r := 1) le_rfl
  obtain ⟨cᵣ, hcᵣ, hsᵣ⟩ := kernelK1_slice_bound (d := d) (r := r) hr
  let M : ℝ := c₁ + cᵣ ^ r
  let γ : ℝ := 2 * (d : ℝ) + 1 / 2
  let β₁ : ℝ := 1 / 2
  let βᵣ : ℝ := 1 / 2 + 2 * (d : ℝ) * (1 - 1 / r)
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hM : 0 ≤ M := add_nonneg hc₁.le (Real.rpow_nonneg hcᵣ.le r)
  have hrel₁ : (γ - β₁) * (1 : ℝ) = 2 * (d : ℝ) := by
    dsimp [γ, β₁]
    ring
  have hrelᵣ : (γ - βᵣ) * r = 2 * (d : ℝ) := by
    dsimp [γ, βᵣ]
    field_simp [ne_of_gt hrpos]
    ring
  refine ⟨M, hM, ?_⟩
  intro t ht q hq hqr
  let f : GKEK.Phase d → ℝ := fun y => ‖kernelK1 (d := d) (t, y)‖
  have hf : Measurable f := by
    exact (kernelK1_measurable.norm).comp (Measurable.prodMk measurable_const measurable_id)
  have hf0 : ∀ y, 0 ≤ f y := fun y => norm_nonneg _
  have hs₁t := hs₁ t ht
  have hsᵣt := hsᵣ t ht
  have hbound₁ :
      (eLpNorm f (ENNReal.ofReal 1) volume).toReal ≤ c₁ * Real.rpow t (-β₁) := by
    simpa [f, β₁, γ] using hs₁t.2
  have hboundᵣ :
      (eLpNorm f (ENNReal.ofReal r) volume).toReal ≤ cᵣ * Real.rpow t (-βᵣ) := by
    simpa [f, βᵣ, γ] using hsᵣt.2
  have hweighted₁ := weightedSlice_lintegral_le
    (μ := volume) (k := f) (r := 1) (γ := γ) (β := β₁) (C := c₁) (T := t)
    one_pos ht hc₁.le hrel₁ hf.aestronglyMeasurable hf0 hs₁t.1 hbound₁
  have hweightedᵣ := weightedSlice_lintegral_le
    (μ := volume) (k := f) (r := r) (γ := γ) (β := βᵣ) (C := cᵣ) (T := t)
    hrpos ht hcᵣ.le hrelᵣ hf.aestronglyMeasurable hf0 hsᵣt.1 hboundᵣ
  have hqbound := interpolate_unweightSlice_lintegral_le
    (μ := volume) (f := f) (q := q) (r := r) (γ := γ) (D := 2 * (d : ℝ))
    (M₁ := c₁) (Mᵣ := cᵣ ^ r) (T := t)
    ht hf hf0 hq hqr hc₁.le (Real.rpow_nonneg hcᵣ.le r)
    (by simpa [Real.rpow_one] using hweighted₁)
    (by simpa using hweightedᵣ)
  simpa [M, f, γ] using hqbound

private theorem truncatedKernelThreshold_lintegrals {d : ℕ}
    (hd : 0 < d) (τ₀ : ℝ) (hτ₀ : 1 ≤ τ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 2 ≤ p → p < 2 + 1 / (d : ℝ) →
      let q : ℝ := (1 / 2 + 1 / p)⁻¹
      let G : ℝ × GKEK.Phase d → ℝ :=
        fun z => GKEK.Internal.Regularity.retardedKernel z.1 z.2
      let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d :=
        fun z => z.1 • GKEK.gradQ G z + GKEK.gradP G z
      let Gτ : ℝ × GKEK.Phase d → ℝ :=
        fun z => if 0 < z.1 ∧ z.1 ≤ τ₀ then |G z| else 0
      let k₁τ : ℝ × GKEK.Phase d → ℝ :=
        fun z => if 0 < z.1 ∧ z.1 ≤ τ₀ then ‖k₁ z‖ else 0
      (∫⁻ z, ENNReal.ofReal (Gτ z ^ q) ∂volume) ≤ ENNReal.ofReal C ∧
      (∫⁻ z, ENNReal.ofReal (k₁τ z ^ q) ∂volume) ≤
        ENNReal.ofReal (C / (2 + 1 / (d : ℝ) - p)) := by
  let rstar : ℝ := 1 + 1 / (4 * (d : ℝ) + 1)
  let pstar : ℝ := 2 + 1 / (d : ℝ)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hrstar : 1 ≤ rstar := by
    dsimp [rstar]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨MG, hMG, hGslice⟩ := kernelG_slice_interpolation (d := d) (r := rstar) hrstar
  obtain ⟨MK, hMK, hKslice⟩ := kernelK1_slice_interpolation (d := d) (r := rstar) hrstar
  let CG : ℝ := 2 * MG * τ₀
  let CK : ℝ := MK * τ₀ * (pstar + 2) / (2 * (d : ℝ))
  let C : ℝ := max CG CK + 1
  have hCG0 : 0 ≤ CG := by dsimp [CG]; positivity
  have hCK0 : 0 ≤ CK := by dsimp [CK, pstar]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hCGC : CG ≤ C := by dsimp [C]; linarith [le_max_left CG CK]
  have hCKC : CK ≤ C := by dsimp [C]; linarith [le_max_right CG CK]
  refine ⟨C, hCpos, ?_⟩
  intro p hp hpstar
  have hpden : 0 < p + 2 := by linarith
  let q : ℝ := (1 / 2 + 1 / p)⁻¹
  let G : ℝ × GKEK.Phase d → ℝ :=
    fun z => GKEK.Internal.Regularity.retardedKernel z.1 z.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => z.1 • GKEK.gradQ G z + GKEK.gradP G z
  let Gτ : ℝ × GKEK.Phase d → ℝ :=
    fun z => if 0 < z.1 ∧ z.1 ≤ τ₀ then |G z| else 0
  let k₁τ : ℝ × GKEK.Phase d → ℝ :=
    fun z => if 0 < z.1 ∧ z.1 ≤ τ₀ then ‖k₁ z‖ else 0
  have hqfacts := kernelThreshold_q_range hd hp hpstar
  have hq : 1 ≤ q := by simpa [q] using hqfacts.1
  have hqr : q ≤ rstar := by simpa [q, rstar] using hqfacts.2
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let aG : ℝ := 2 * (d : ℝ) * (q - 1)
  let aK : ℝ := q * (2 * (d : ℝ) + 1 / 2) - 2 * (d : ℝ)
  have hafacts := kernelThreshold_exponent_facts hd hp hpstar
  change 0 ≤ aG ∧ aG ≤ 1 / 2 ∧ 0 ≤ aK ∧ aK < 1 ∧
    1 - aK = 2 * (d : ℝ) * (pstar - p) / (p + 2) at hafacts
  rcases hafacts with ⟨haG0, haGhalf, haK0, haKlt, hidentity⟩
  have htimeG : 2 * (d : ℝ) - 2 * (d : ℝ) * q = -aG := by
    dsimp [aG]
    ring
  have htimeK :
      2 * (d : ℝ) - (2 * (d : ℝ) + 1 / 2) * q = -aK := by
    dsimp [aK]
    ring
  let fG : ℝ × GKEK.Phase d → ℝ := fun z => |kernelG (d := d) z|
  let fK : ℝ × GKEK.Phase d → ℝ := fun z => ‖kernelK1 (d := d) z‖
  have hpowG : Measurable (fun z => ENNReal.ofReal (fG z ^ q)) := by
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_rpow_const hqpos.le).measurable.comp
        (kernelG_measurable.abs))
  have hpowK : Measurable (fun z => ENNReal.ofReal (fK z ^ q)) := by
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_rpow_const hqpos.le).measurable.comp
        (kernelK1_measurable.norm))
  have hGsliceA : ∀ t : ℝ, 0 < t → t ≤ τ₀ →
      (∫⁻ y : GKEK.Phase d, ENNReal.ofReal (fG (t, y) ^ q) ∂volume) ≤
        ENNReal.ofReal (MG * t ^ (-aG)) := by
    intro t ht htτ
    have h := hGslice t ht q hq hqr
    rw [htimeG] at h
    simpa [fG, kernelG] using h
  have hKsliceA : ∀ t : ℝ, 0 < t → t ≤ τ₀ →
      (∫⁻ y : GKEK.Phase d, ENNReal.ofReal (fK (t, y) ^ q) ∂volume) ≤
        ENNReal.ofReal (MK * t ^ (-aK)) := by
    intro t ht htτ
    have h := hKslice t ht q hq hqr
    rw [htimeK] at h
    simpa [fK, kernelK1, k₁, G, kernelG] using h
  have hGjoint := lintegral_strip_power_of_slice
    (d := d) (f := fG) (q := q) (a := aG) (M := MG) (T := τ₀)
    hτ₀ hMG haG0 (by linarith [haGhalf]) hpowG hGsliceA
  have hKjoint := lintegral_strip_power_of_slice
    (d := d) (f := fK) (q := q) (a := aK) (M := MK) (T := τ₀)
    hτ₀ hMK haK0 haKlt hpowK hKsliceA
  have hG_eq : G = kernelG := by
    funext z
    rfl
  have hk₁_eq : k₁ = kernelK1 := by
    funext z
    dsimp [k₁, kernelK1]
    rw [hG_eq]
  have hGpoint : ∀ z, ENNReal.ofReal (Gτ z ^ q) =
      (if 0 < z.1 ∧ z.1 ≤ τ₀ then ENNReal.ofReal (fG z ^ q) else 0) := by
    intro z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ τ₀
    · simp [Gτ, G, fG, kernelG, hz]
    · simp [Gτ, G, hz, Real.zero_rpow, hqpos.ne']
  have hKpoint : ∀ z, ENNReal.ofReal (k₁τ z ^ q) =
      (if 0 < z.1 ∧ z.1 ≤ τ₀ then ENNReal.ofReal (fK z ^ q) else 0) := by
    intro z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ τ₀
    · simp [k₁τ, fK, hk₁_eq, hz]
    · simp [k₁τ, hk₁_eq, hz, Real.zero_rpow, hqpos.ne']
  have hGcoefficient : MG * τ₀ / (1 - aG) ≤ CG := by
    have hrecip : 1 / (1 - aG) ≤ 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - aG)).2
      nlinarith [haGhalf]
    calc
      MG * τ₀ / (1 - aG) = (MG * τ₀) * (1 / (1 - aG)) := by ring
      _ ≤ (MG * τ₀) * 2 := mul_le_mul_of_nonneg_left hrecip
        (mul_nonneg hMG (le_trans (by norm_num) hτ₀))
      _ = CG := by dsimp [CG]; ring
  have hdiff : 0 < pstar - p := by dsimp [pstar]; linarith
  have hdenK : 0 < 1 - aK := by linarith
  have hrecipK : 1 / (1 - aK) ≤ (pstar + 2) / (2 * (d : ℝ) * (pstar - p)) := by
    apply (div_le_iff₀ hdenK).2
    rw [hidentity]
    have hcancel :
        (pstar + 2) / (2 * (d : ℝ) * (pstar - p)) *
          (2 * (d : ℝ) * (pstar - p) / (p + 2)) =
        (pstar + 2) / (p + 2) := by
      field_simp [ne_of_gt hdR, ne_of_gt hdiff]
    rw [hcancel]
    exact (le_div_iff₀ hpden).2 (by linarith [hdR])
  have hKcoefficient : MK * τ₀ / (1 - aK) ≤ CK / (pstar - p) := by
    have hbase : 0 ≤ MK * τ₀ := mul_nonneg hMK (le_trans (by norm_num) hτ₀)
    have hcoeff :
        MK * τ₀ / (1 - aK) ≤
          MK * τ₀ * ((pstar + 2) / (2 * (d : ℝ) * (pstar - p))) := by
      calc
        MK * τ₀ / (1 - aK) = (MK * τ₀) * (1 / (1 - aK)) := by ring
        _ ≤ MK * τ₀ * ((pstar + 2) / (2 * (d : ℝ) * (pstar - p))) :=
          mul_le_mul_of_nonneg_left hrecipK hbase
    have hcoeffEq :
        MK * τ₀ * ((pstar + 2) / (2 * (d : ℝ) * (pstar - p))) = CK / (pstar - p) := by
      dsimp [CK]
      field_simp [ne_of_gt hdR, ne_of_gt hdiff]
    rw [hcoeffEq] at hcoeff
    exact hcoeff
  constructor
  · calc
      (∫⁻ z, ENNReal.ofReal (Gτ z ^ q) ∂volume) =
          ∫⁻ z, (if 0 < z.1 ∧ z.1 ≤ τ₀ then
            ENNReal.ofReal (fG z ^ q) else 0) ∂volume := by
              apply lintegral_congr
              exact hGpoint
      _ ≤ ENNReal.ofReal (MG * τ₀ / (1 - aG)) := hGjoint
      _ ≤ ENNReal.ofReal CG := ENNReal.ofReal_le_ofReal hGcoefficient
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hCGC
  · calc
      (∫⁻ z, ENNReal.ofReal (k₁τ z ^ q) ∂volume) =
          ∫⁻ z, (if 0 < z.1 ∧ z.1 ≤ τ₀ then
            ENNReal.ofReal (fK z ^ q) else 0) ∂volume := by
              apply lintegral_congr
              exact hKpoint
      _ ≤ ENNReal.ofReal (MK * τ₀ / (1 - aK)) := hKjoint
      _ ≤ ENNReal.ofReal (CK / (pstar - p)) :=
          ENNReal.ofReal_le_ofReal hKcoefficient
      _ ≤ ENNReal.ofReal (C / (pstar - p)) := by
          apply ENNReal.ofReal_le_ofReal
          exact div_le_div_of_nonneg_right hCKC (le_of_lt hdiff)

/-- Task the kernel threshold step in the proof of the whole-space gain of integrability. -/
theorem truncatedKernelThreshold {d : ℕ}
    (hd : 0 < d) (τ₀ : ℝ) (hτ₀ : 1 ≤ τ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 2 ≤ p → p < 2 + 1 / (d : ℝ) →
      let q : ℝ := (1 / 2 + 1 / p)⁻¹
      let G : ℝ × GKEK.Phase d → ℝ :=
        fun z => GKEK.Internal.Regularity.retardedKernel z.1 z.2
      let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d :=
        fun z => z.1 • GKEK.gradQ G z + GKEK.gradP G z
      let Gτ : ℝ × GKEK.Phase d → ℝ :=
        fun z => if 0 < z.1 ∧ z.1 ≤ τ₀ then |G z| else 0
      let k₁τ : ℝ × GKEK.Phase d → ℝ :=
        fun z => if 0 < z.1 ∧ z.1 ≤ τ₀ then ‖k₁ z‖ else 0
      MemLp Gτ (ENNReal.ofReal q) volume ∧
      MemLp k₁τ (ENNReal.ofReal q) volume ∧
      (eLpNorm Gτ (ENNReal.ofReal q) volume).toReal ^ q ≤ C ∧
      (eLpNorm k₁τ (ENNReal.ofReal q) volume).toReal ^ q ≤
        C / (2 + 1 / (d : ℝ) - p) := by
  obtain ⟨C, hC, hjoint⟩ := truncatedKernelThreshold_lintegrals hd τ₀ hτ₀
  refine ⟨C, hC, ?_⟩
  intro p hp hpstar
  let q : ℝ := (1 / 2 + 1 / p)⁻¹
  let G : ℝ × GKEK.Phase d → ℝ :=
    fun z => GKEK.Internal.Regularity.retardedKernel z.1 z.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => z.1 • GKEK.gradQ G z + GKEK.gradP G z
  let Gτ : ℝ × GKEK.Phase d → ℝ :=
    fun z => if 0 < z.1 ∧ z.1 ≤ τ₀ then |G z| else 0
  let k₁τ : ℝ × GKEK.Phase d → ℝ :=
    fun z => if 0 < z.1 ∧ z.1 ≤ τ₀ then ‖k₁ z‖ else 0
  have hq : 0 < q := by
    have h := kernelThreshold_q_range hd hp hpstar
    exact lt_of_lt_of_le zero_lt_one (by simpa [q] using h.1)
  have hG_eq : G = kernelG := by
    funext z
    rfl
  have hk₁_eq : k₁ = kernelK1 := by
    funext z
    dsimp [k₁, kernelK1]
    rw [hG_eq]
  have hGmeas : Measurable Gτ := by
    simpa [Gτ, hG_eq] using truncatedKernelG_measurable (d := d) τ₀
  have hKmeas : Measurable k₁τ := by
    simpa [k₁τ, hk₁_eq] using
      truncatedKernelK1_measurable (d := d) τ₀
  have hGnonneg : ∀ z, 0 ≤ Gτ z := by
    intro z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ τ₀ <;> simp [Gτ, hz]
  have hKnonneg : ∀ z, 0 ≤ k₁τ z := by
    intro z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ τ₀ <;> simp [k₁τ, hz]
  have hGintegrand : ∀ z,
      ‖Gτ z‖ₑ ^ q = ENNReal.ofReal (Gτ z ^ q) := by
    intro z
    rw [Real.eNorm_eq_ofReal (hGnonneg z)]
    rw [ENNReal.ofReal_rpow_of_nonneg (hGnonneg z) hq.le]
  have hKintegrand : ∀ z,
      ‖k₁τ z‖ₑ ^ q = ENNReal.ofReal (k₁τ z ^ q) := by
    intro z
    rw [Real.eNorm_eq_ofReal (hKnonneg z)]
    rw [ENNReal.ofReal_rpow_of_nonneg (hKnonneg z) hq.le]
  have hjointp := hjoint p hp hpstar
  have hGbound :
      (∫⁻ z, ‖Gτ z‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal C := by
    calc
      (∫⁻ z, ‖Gτ z‖ₑ ^ q ∂volume) =
          ∫⁻ z, ENNReal.ofReal (Gτ z ^ q) ∂volume := by
            apply lintegral_congr
            intro z
            exact hGintegrand z
      _ ≤ ENNReal.ofReal C := hjointp.1
  have hdiff : 0 < 2 + 1 / (d : ℝ) - p := by linarith
  have hKbase : 0 ≤ C / (2 + 1 / (d : ℝ) - p) :=
    div_nonneg hC.le (le_of_lt hdiff)
  have hKbound :
      (∫⁻ z, ‖k₁τ z‖ₑ ^ q ∂volume) ≤
        ENNReal.ofReal (C / (2 + 1 / (d : ℝ) - p)) := by
    calc
      (∫⁻ z, ‖k₁τ z‖ₑ ^ q ∂volume) =
          ∫⁻ z, ENNReal.ofReal (k₁τ z ^ q) ∂volume := by
            apply lintegral_congr
            intro z
            exact hKintegrand z
      _ ≤ ENNReal.ofReal (C / (2 + 1 / (d : ℝ) - p)) := hjointp.2
  have hGmem := memLp_and_power_le_of_lintegral_le
    (μ := volume) (f := Gτ) (q := q) (B := C) hq hC.le
    hGmeas.aestronglyMeasurable hGbound
  have hKmem := memLp_and_power_le_of_lintegral_le
    (μ := volume) (f := k₁τ) (q := q)
    (B := C / (2 + 1 / (d : ℝ) - p)) hq hKbase
    hKmeas.aestronglyMeasurable hKbound
  exact ⟨hGmem.1, hKmem.1, hGmem.2, hKmem.2⟩

end GKEK.Internal.Regularity
