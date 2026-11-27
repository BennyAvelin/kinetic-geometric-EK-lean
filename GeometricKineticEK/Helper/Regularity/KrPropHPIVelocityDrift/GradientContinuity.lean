/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.gradP

/-! # Continuity of the momentum-gradient norm

The velocity drift step in the proof of the kinetic Poincaré inequality with error, supporting the
trajectory argument. -/

@[expose] public section

open scoped ContDiff

namespace GKEK.Internal.Regularity

private instance instHpiGradientContinuityTimePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r z => norm_smul_le r z)

private instance instHpiGradientContinuityTimePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private def hpiGradientContinuityPhaseMomentum {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem hpiGradientContinuityPhaseMomentum_apply {d : ℕ}
    (p : GKEK.Pos d) :
    hpiGradientContinuityPhaseMomentum p = GKEK.Phase.mk 0 p := by
  change WithLp.toLp 2 (0, p) = WithLp.toLp 2 (0, p)
  rfl

private theorem hpiGradientContinuityPhaseMomentumAdd {d : ℕ}
    (q p : GKEK.Pos d) :
    hpiGradientContinuityPhaseMomentum p + GKEK.Phase.mk q 0 =
      GKEK.Phase.mk q p := by
  apply WithLp.ofLp_injective 2
  simp [hpiGradientContinuityPhaseMomentum, GKEK.Phase.mk, WithLp.ofLp_add]

private def hpiGradientContinuityMomentumInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod hpiGradientContinuityPhaseMomentum

private theorem hpiGradientContinuityMomentumSliceFDeriv {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      (fderiv ℝ f z).comp hpiGradientContinuityMomentumInjection := by
  let P := hpiGradientContinuityMomentumInjection (d := d)
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : P p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [P, a, hpiGradientContinuityMomentumInjection]
    · change hpiGradientContinuityPhaseMomentum p + GKEK.Phase.mk z.2.q 0 = _
      exact hpiGradientContinuityPhaseMomentumAdd z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hpoint : P z.2.p + a = z := by
    rw [hmap, hphase]
  have hA : HasFDerivAt (fun p : GKEK.Pos d => P p + a) P z.2.p :=
    (P.hasFDerivAt (x := z.2.p)).add_const a
  have houter : DifferentiableAt ℝ f (P z.2.p + a) := by
    rw [hpoint]
    exact hf
  have hcomp := fderiv_comp (f := fun p : GKEK.Pos d => P p + a) (g := f)
    z.2.p houter hA.differentiableAt
  rw [hA.fderiv, hpoint] at hcomp
  have hslice : (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => f (P p + a) := by
    funext p
    rw [hmap]
  rw [hslice]
  exact hcomp

private theorem hpiGradientContinuityFDerivNorm {d : ℕ}
    (g : GKEK.Pos d → ℝ) (x : GKEK.Pos d) :
    ‖fderiv ℝ g x‖ = ‖gradient g x‖ := by
  rw [← (InnerProductSpace.toDual ℝ (GKEK.Pos d)).norm_map]
  simp

private theorem hpiGradientContinuityNormGradP {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hf : DifferentiableAt ℝ f z) :
    ‖GKEK.gradP f z‖ = ‖(fderiv ℝ f z).comp hpiGradientContinuityMomentumInjection‖ := by
  let slice : GKEK.Pos d → ℝ := fun p => f (z.1, GKEK.Phase.mk z.2.q p)
  change ‖gradient slice z.2.p‖ = _
  calc
    ‖gradient slice z.2.p‖ = ‖fderiv ℝ slice z.2.p‖ :=
      (hpiGradientContinuityFDerivNorm slice z.2.p).symm
    _ = ‖(fderiv ℝ f z).comp hpiGradientContinuityMomentumInjection‖ := by
      rw [hpiGradientContinuityMomentumSliceFDeriv f z hf]

/-- The velocity drift step in the proof of the kinetic Poincaré inequality with error. On an open
set, the norm of the momentum gradient of a `C¹` function is continuous. -/
theorem hpi_continuousOn_norm_gradP {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (U : Set (ℝ × GKEK.Phase d))
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fun z => ‖GKEK.gradP f z‖) U := by
  have hfd : ContinuousOn (fun z => fderiv ℝ f z) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hcomp : ContinuousOn
      (fun z => (fderiv ℝ f z).comp hpiGradientContinuityMomentumInjection) U :=
    hfd.clm_comp continuousOn_const
  have hnorm := hcomp.norm
  apply hnorm.congr
  intro z hz
  have hdiff : DifferentiableAt ℝ f z :=
    (hf.differentiableOn (by norm_num) z hz).differentiableAt (hU.mem_nhds hz)
  exact hpiGradientContinuityNormGradP f z hdiff

end GKEK.Internal.Regularity

end
