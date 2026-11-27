/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Position integration by parts for smooth weighted tests
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private def smoothPositionIbpDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem smoothPositionIbp_gradQ_coord_eq_fderiv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => φ z.2) (0, x) i =
      fderiv ℝ φ x (smoothPositionIbpDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let qslice : GKEK.Pos d → ℝ := fun q => φ (GKEK.Phase.mk q x.p)
  have hslice : ContDiff ℝ 1 qslice := by
    let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
        (LinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
    let f : GKEK.Pos d → GKEK.Phase d := fun q => GKEK.Phase.mk q x.p
    have hmap (q : GKEK.Pos d) : f q = L q + f 0 := by
      change WithLp.toLp 2 (q, x.p) =
        WithLp.toLp 2 (q, 0) + WithLp.toLp 2 (0, x.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
      intro q
      simpa using hmap q)
    have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) :=
      (⟨A, A.continuous_of_finiteDimensional⟩ :
        GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d).contDiff
    simpa [Function.comp_def, A, f, qslice] using hφ.comp hAc
  have hsliceDiff : DifferentiableAt ℝ qslice x.q :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hφDiff : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
    have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
        (x.q + (0 : ℝ) • e) := by simpa using hsliceDiff.hasFDerivAt
    simpa [Function.comp_def] using hq0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • smoothPositionIbpDirection i))
      (fderiv ℝ φ x (smoothPositionIbpDirection i)) 0 :=
    hφDiff.hasFDerivAt.hasLineDerivAt (smoothPositionIbpDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p = x + t • smoothPositionIbpDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [smoothPositionIbpDirection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => φ (x + t • smoothPositionIbpDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  change gradient qslice x.q i = fderiv ℝ φ x (smoothPositionIbpDirection i)
  rw [show gradient qslice x.q i = fderiv ℝ qslice x.q e by
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left]
  calc
    fderiv ℝ qslice x.q e = deriv (fun t : ℝ => qslice (x.q + t • e)) 0 :=
      hcoord.deriv.symm
    _ = deriv (fun t : ℝ => φ (x + t • smoothPositionIbpDirection i)) 0 := by
      rw [hfun]
    _ = fderiv ℝ φ x (smoothPositionIbpDirection i) := hphaseLine.deriv

private theorem smoothPositionIbp_fderiv_apply_continuous {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (v : GKEK.Phase d) :
    Continuous (fun x => fderiv ℝ f x v) := by
  have hF : ContDiff ℝ 0 (fun y : GKEK.Phase d × GKEK.Phase d =>
      fderiv ℝ f y.1 y.2) := hf.contDiff_fderiv_apply (m := 0) (by norm_num)
  have hmap : ContDiff ℝ 0 (fun x : GKEK.Phase d => (x, v)) := by fun_prop
  have hcomp : ContDiff ℝ 0 (fun x : GKEK.Phase d => fderiv ℝ f x v) := by
    simpa [Function.comp_def] using hF.comp hmap
  exact hcomp.continuous

/-- A step in the proof of item (item:weighted-tests-convergence): integration by parts in each
configuration coordinate, expressed using the frozen position gradient. -/
theorem integral_mul_gradQ_eq_neg {d : ℕ} (f ψ : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ 1 f) (hψ : GKEK.IsPhaseTest ψ) (i : Fin d) :
    (∫ x, f x * GKEK.gradQ (fun z => ψ z.2) (0, x) i ∂volume) =
      -∫ x, GKEK.gradQ (fun z => f z.2) (0, x) i * ψ x ∂volume := by
  let v := smoothPositionIbpDirection i
  have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by norm_num)
  have hfderivCont := smoothPositionIbp_fderiv_apply_continuous f hf v
  have hψderivCont := smoothPositionIbp_fderiv_apply_continuous ψ hψ1 v
  have hfderivMulψ : Integrable (fun x : GKEK.Phase d => fderiv ℝ f x v * ψ x) volume := by
    exact (hfderivCont.mul hψ1.continuous).integrable_of_hasCompactSupport hψ.2.mul_left
  have hfMulψderiv : Integrable (fun x : GKEK.Phase d => f x * fderiv ℝ ψ x v) volume := by
    have hψderivSupport : HasCompactSupport (fun x : GKEK.Phase d => fderiv ℝ ψ x v) := by
      change HasCompactSupport (fderiv ℝ ψ · v)
      exact HasCompactSupport.fderiv_apply (𝕜 := ℝ) hψ.2 v
    exact (hf.continuous.mul hψderivCont).integrable_of_hasCompactSupport
      hψderivSupport.mul_left
  have hfMulψ : Integrable (fun x : GKEK.Phase d => f x * ψ x) volume := by
    exact (hf.continuous.mul hψ1.continuous).integrable_of_hasCompactSupport hψ.2.mul_left
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hfderivMulψ hfMulψderiv hfMulψ
    (fun _ _ => (hf.differentiable (by norm_num)).differentiableAt)
    (fun _ _ => (hψ1.differentiable (by norm_num)).differentiableAt)
  have hleft : (fun x : GKEK.Phase d =>
      f x * GKEK.gradQ (fun z => ψ z.2) (0, x) i) =
      fun x => f x * fderiv ℝ ψ x v := by
    funext x
    rw [smoothPositionIbp_gradQ_coord_eq_fderiv ψ hψ1 i x]
  have hright : (fun x : GKEK.Phase d => fderiv ℝ f x v * ψ x) =
      fun x => GKEK.gradQ (fun z => f z.2) (0, x) i * ψ x := by
    funext x
    rw [← smoothPositionIbp_gradQ_coord_eq_fderiv f hf i x]
  calc
    (∫ x, f x * GKEK.gradQ (fun z => ψ z.2) (0, x) i ∂volume) =
        ∫ x, f x * fderiv ℝ ψ x v ∂volume := by rw [hleft]
    _ = -∫ x, fderiv ℝ f x v * ψ x ∂volume := hparts
    _ = -∫ x, GKEK.gradQ (fun z => f z.2) (0, x) i * ψ x ∂volume := by rw [hright]

end GKEK.Internal.Cauchy

end
