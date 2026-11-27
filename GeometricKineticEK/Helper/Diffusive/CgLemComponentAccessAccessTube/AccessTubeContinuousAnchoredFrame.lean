/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTransportAlongInterval
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous anchored frames along access arcs
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set
open scoped ContDiff

/-- The access tube step in the proof of Lemma (cg:lem:component-access): a smooth regular
centerline that agrees with the affine axis on an interval admits a continuous transverse frame
anchored to that axis, with an invertible longitudinal-transverse linear map at every point of the
arc. -/
theorem accessTubeContinuousAnchoredFrame
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (a c d b : ℝ)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (C : ℝ → F) (hC : ContDiff ℝ ∞ C)
    (hreg : ∀ t ∈ Icc a b, deriv C t ≠ 0)
    (haxis : EqOn C (fun s => z + L (s, 0)) (Icc c d)) :
    ∃ frame : ℝ → H →L[ℝ] F,
      Continuous frame ∧
      (∀ t ∈ Icc c d,
        frame t = (L : (ℝ × H) →L[ℝ] F).comp (ContinuousLinearMap.inr ℝ ℝ H)) ∧
      ∀ t ∈ Icc a b, ∃ B : (ℝ × H) ≃L[ℝ] F,
        ∀ w y, B (w, y) = w • deriv C t + frame t y := by
  let v : ℝ → F := deriv C
  have hv : ContinuousOn v (Icc a b) := by
    exact (hC.continuous_deriv (by simp)).continuousOn
  have hv0 : ∀ t ∈ Icc a b, v t ≠ 0 := hreg
  have hderiv_axis : ∀ t ∈ Icc c d, deriv C t =
      (L : (ℝ × H) →L[ℝ] F) (1, 0) := by
    intro t ht
    have hfAt : HasFDerivAt C (fderiv ℝ C t) t :=
      (hC.differentiable (by simp) t).hasFDerivAt
    let D : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)
    have hpair : HasFDerivAt (fun x : ℝ => (x, (0 : H))) (D.prod 0) t := by
      exact (hasDerivAt_id t).hasFDerivAt.prodMk
        (hasFDerivAt_const (0 : H) t)
    have hcurve : HasFDerivAt (fun x : ℝ => z + L (x, (0 : H)))
        ((L : (ℝ × H) →L[ℝ] F).comp (D.prod 0)) t := by
      have hcomp := ((L : (ℝ × H) →L[ℝ] F).hasFDerivAt).comp t hpair
      exact hcomp.const_add z
    have hunique : UniqueDiffWithinAt ℝ (Icc c d) t :=
      (uniqueDiffOn_Icc hcd).uniqueDiffWithinAt ht
    have hEqWithin : fderivWithin ℝ C (Icc c d) t =
        fderivWithin ℝ (fun x : ℝ => z + L (x, (0 : H))) (Icc c d) t :=
      fderivWithin_congr' (fun x hx => haxis hx) ht
    have hderiv : fderiv ℝ C t =
        (L : (ℝ × H) →L[ℝ] F).comp (D.prod 0) := by
      calc
        fderiv ℝ C t = fderivWithin ℝ C (Icc c d) t :=
          (hfAt.hasFDerivWithinAt.fderivWithin hunique).symm
        _ = fderivWithin ℝ (fun x : ℝ => z + L (x, (0 : H)))
            (Icc c d) t := hEqWithin
        _ = fderiv ℝ (fun x : ℝ => z + L (x, (0 : H))) t :=
          (hcurve.hasFDerivWithinAt.fderivWithin hunique).trans hcurve.fderiv.symm
        _ = (L : (ℝ × H) →L[ℝ] F).comp (D.prod 0) := hcurve.fderiv
    change (fderiv ℝ C t) 1 = (L : (ℝ × H) →L[ℝ] F) (1, 0)
    rw [hderiv]
    simp [D]
  have hconst : EqOn v (fun _ => v c) (Icc c d) := by
    intro t ht
    change deriv C t = deriv C c
    rw [hderiv_axis t ht, hderiv_axis c ⟨le_rfl, hcd.le⟩]
  obtain ⟨B, hBcontinuous, hBidentity, hBtransport⟩ :=
    accessTubeTransportAlongInterval a c d b hac hcd.le hdb v hv hv0 hconst
  let transverse : H →L[ℝ] F :=
    (L : (ℝ × H) →L[ℝ] F).comp (ContinuousLinearMap.inr ℝ ℝ H)
  let frame : ℝ → H →L[ℝ] F := fun t => (B t).comp transverse
  have hframecontinuous : Continuous frame := by
    dsimp [frame, transverse]
    fun_prop
  refine ⟨frame, hframecontinuous, ?_, ?_⟩
  · intro t ht
    dsimp [frame, transverse]
    rw [hBidentity ht]
    simp
  · intro t ht
    have htransport := hBtransport t ht
    have hcenter : B t ((L : (ℝ × H) →L[ℝ] F) (1, 0)) = deriv C t := by
      calc
        B t ((L : (ℝ × H) →L[ℝ] F) (1, 0)) = B t (v c) := by
          rw [← hderiv_axis c ⟨le_rfl, hcd.le⟩]
        _ = v t := htransport.1
        _ = deriv C t := rfl
    let accessTubeContinuousAnchoredFrameCompleteF : CompleteSpace F :=
      FiniteDimensional.completeSpace ℝ F
    let eB : F ≃L[ℝ] F :=
      @ContinuousLinearEquiv.ofBijective ℝ ℝ inferInstance inferInstance
        (RingHom.id ℝ) F inferInstance inferInstance F inferInstance inferInstance
        (RingHom.id ℝ) inferInstance inferInstance inferInstance
        accessTubeContinuousAnchoredFrameCompleteF
        accessTubeContinuousAnchoredFrameCompleteF inferInstance (B t)
        (LinearMap.ker_eq_bot.mpr htransport.2.1)
        (LinearMap.range_eq_top.mpr htransport.2.2)
    have heB : (eB : F → F) = B t := by
      exact ContinuousLinearEquiv.coeFn_ofBijective (B t)
        (LinearMap.ker_eq_bot.mpr htransport.2.1)
        (LinearMap.range_eq_top.mpr htransport.2.2)
    refine ⟨L.trans eB, ?_⟩
    intro w y
    change eB ((L : (ℝ × H) →L[ℝ] F) (w, y)) =
      w • deriv C t + frame t y
    rw [heB]
    have hpair : (w, y) = w • (1, (0 : H)) + (0, y) := by
      ext <;> simp
    rw [hpair]
    simp only [map_add, map_smul]
    rw [hcenter]
    rfl

end GKEK.Internal.Diffusive

end
