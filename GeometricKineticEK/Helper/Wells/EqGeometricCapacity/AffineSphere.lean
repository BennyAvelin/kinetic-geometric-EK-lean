/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Std.StdRegularLevelSet

/-!
# Affine spheres are `C¹` hypersurfaces
-/

@[expose] public section

open scoped ContDiff

namespace GKEK.Internal.Wells

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (eq:geometric-capacity): the tilted terminal ellipsoids and the
`C¹` hypersurface definition. -/
theorem isC1Hypersurface_affineSphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (T : E ≃L[ℝ] E) (c : E)
    (r : ℝ) (hr : 0 < r) :
    GKEK.IsC1Hypersurface {x : E | ‖T (x - c)‖ = r} hm := by
  letI instWellsAffineSphereContinuousSMul : ContinuousSMul ℝ E :=
    IsBoundedSMul.continuousSMul
  let f : E → ℝ := fun x => ‖T (x - c)‖ ^ 2
  have hT : ContDiff ℝ 1 (fun x : E => T (x - c)) := by
    exact T.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf : ContDiff ℝ 1 f := by
    dsimp [f]
    exact (contDiff_norm_sq ℝ).comp hT
  have hregular : ∀ x, f x = r ^ 2 → fderiv ℝ f x ≠ 0 := by
    intro x hx
    have hTdiff : DifferentiableAt ℝ (fun y : E => T (y - c)) x :=
      hT.contDiffAt.differentiableAt (by norm_num)
    have hnormCont : ContDiff ℝ 1 (fun y : E => ‖y‖ ^ 2) :=
      contDiff_norm_sq ℝ
    have hnormdiff : DifferentiableAt ℝ (fun y : E => ‖y‖ ^ 2) (T (x - c)) :=
      hnormCont.contDiffAt.differentiableAt (by norm_num)
    have hcomp : fderiv ℝ f x =
        (fderiv ℝ (fun y : E => ‖y‖ ^ 2) (T (x - c))).comp
          (fderiv ℝ (fun y : E => T (y - c)) x) := by
      change fderiv ℝ ((fun y : E => ‖y‖ ^ 2) ∘ (fun y : E => T (y - c))) x = _
      exact fderiv_comp x hnormdiff hTdiff
    have hTderiv : fderiv ℝ (fun y : E => T (y - c)) x =
        T.toContinuousLinearMap := by
      have h := (T.toContinuousLinearMap.hasFDerivAt (x := x - c)).comp x
        ((hasFDerivAt_id x).sub_const c)
      exact h.fderiv
    have hv : fderiv ℝ f x (x - c) = 2 * ‖T (x - c)‖ ^ 2 := by
      rw [hcomp, fderiv_norm_sq_apply, hTderiv]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply]
      simp
    have hnormSq : ‖T (x - c)‖ ^ 2 = r ^ 2 := by
      simpa [f] using hx
    have hne : 2 * ‖T (x - c)‖ ^ 2 ≠ 0 := by
      rw [hnormSq]
      positivity
    intro hzero
    apply hne
    rw [← hv, hzero]
    simp
  have hlevel : {x : E | f x = r ^ 2} = {x : E | ‖T (x - c)‖ = r} := by
    ext x
    simp only [Set.mem_ofPred_eq, f]
    exact sq_eq_sq₀ (norm_nonneg (T (x - c))) hr.le
  rw [← hlevel]
  exact GKEK.Internal.Std.regularLevelSet hm f (r ^ 2) hf hregular

end GKEK.Internal.Wells

end
