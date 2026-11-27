/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Frozen.Defs.gradQ
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Frozen.Defs.lapP

/-!
# Slice derivatives of the longitudinal correction
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Laplacian

namespace GKEK.Internal.Cusp

private theorem cuspLongitudinalCorrection_gradient_add_const_at
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (c : ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => f y + c) x = gradient f x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, toDual_gradient]
  rw [fderiv_fun_add hf (differentiableAt_const c)]
  simp

/-- The position and momentum slice derivatives of the correction term in the longitudinal barrier
step in the proof of Proposition (sh:prop:branches). -/
theorem cuspLongitudinalCorrectionSlices {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (Z : ℝ × Phase d → ℝ) (g : ℝ → ℝ) (x : Phase d) (r : ℝ)
    (hg : HasDerivAt g r (WithLp.ofLp (Ψ x.q)).1)
    (hZq : DifferentiableAt ℝ (fun q => Z (0, Phase.mk q x.p)) x.q)
    (hZp : ContDiffAt ℝ 2 (fun p => Z (0, Phase.mk x.q p)) x.p) :
    let ψ := fun w : ℝ × Phase d => Z w + g (WithLp.ofLp (Ψ w.2.q)).1
    inner ℝ x.p (GKEK.gradQ ψ (0, x)) =
        inner ℝ x.p (GKEK.gradQ Z (0, x)) + r * (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 ∧
      GKEK.gradP ψ (0, x) = GKEK.gradP Z (0, x) ∧
      GKEK.lapP ψ (0, x) = GKEK.lapP Z (0, x) := by
  dsimp only
  let first : Chart (d - 1) →L[ℝ] ℝ :=
    WithLp.fstL (p := 2) (𝕜 := ℝ) (α := ℝ)
      (β := EuclideanSpace ℝ (Fin (d - 1)))
  let zq : Pos d → ℝ := fun q => Z (0, Phase.mk q x.p)
  let cq : Pos d → ℝ := fun q => g (first (Ψ q))
  have hΨ : HasFDerivAt (fun q : Pos d => Ψ q)
      Ψ.linearIsometryEquiv.toContinuousLinearMap x.q := by
    have h := Ψ.toContinuousAffineEquiv.toContinuousAffineMap.hasFDerivAt (x := x.q)
    have hlin : Ψ.toContinuousAffineEquiv.toContinuousAffineMap.contLinear =
        Ψ.linearIsometryEquiv.toContinuousLinearMap := by
      ext v
      rfl
    simpa [hlin] using h
  have hcoord : HasFDerivAt (fun q : Pos d => first (Ψ q))
      (first.comp Ψ.linearIsometryEquiv.toContinuousLinearMap) x.q := by
    simpa [Function.comp_def, first] using first.comp_hasFDerivAt hΨ
  have hcorr := hg.comp_hasFDerivAt_of_eq x.q hcoord (by simp [first])
  have hcorrDir : fderiv ℝ cq x.q x.p =
      r * (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 := by
    change fderiv ℝ (g ∘ fun q : Pos d => first (Ψ q)) x.q x.p = _
    rw [hcorr.fderiv]
    simp [ContinuousLinearMap.comp_apply, first]
  have hqsum : DifferentiableAt ℝ (zq + cq) x.q :=
    hZq.add hcorr.differentiableAt
  have hgradZ : inner ℝ x.p (gradient zq x.q) = fderiv ℝ zq x.q x.p := by
    rw [inner_gradient_right]
    simp
  have hgradSum : inner ℝ x.p (gradient (zq + cq) x.q) =
      fderiv ℝ zq x.q x.p + fderiv ℝ cq x.q x.p := by
    rw [inner_gradient_right,
      fderiv_add (f := zq) (g := cq) hZq hcorr.differentiableAt]
    simp
  have hq : inner ℝ x.p (GKEK.gradQ
      (fun w : ℝ × Phase d => Z w + g (WithLp.ofLp (Ψ w.2.q)).1) (0, x)) =
      inner ℝ x.p (GKEK.gradQ Z (0, x)) +
        r * (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 := by
    change inner ℝ x.p (gradient (zq + cq) x.q) =
      inner ℝ x.p (gradient zq x.q) + _
    rw [hgradSum, ← hgradZ, hcorrDir]
  refine ⟨hq, ?_, ?_⟩
  · change gradient
      (fun p : Pos d => Z (0, Phase.mk x.q p) +
        g (first (Ψ (Phase.mk x.q p).q))) x.p =
      gradient (fun p : Pos d => Z (0, Phase.mk x.q p)) x.p
    have hfun : (fun p : Pos d => Z (0, Phase.mk x.q p) +
        g (first (Ψ (Phase.mk x.q p).q))) =
        (fun p : Pos d => Z (0, Phase.mk x.q p) + g (first (Ψ x.q))) := by
      funext p
      simp [GKEK.Phase.mk, GKEK.Phase.q]
    rw [hfun]
    exact cuspLongitudinalCorrection_gradient_add_const_at
      (fun p : Pos d => Z (0, Phase.mk x.q p)) (g (first (Ψ x.q))) x.p
      (hZp.differentiableAt (by norm_num))
  · change Δ
      (fun p : Pos d => Z (0, Phase.mk x.q p) +
        g (first (Ψ (Phase.mk x.q p).q))) x.p =
      Δ (fun p : Pos d => Z (0, Phase.mk x.q p)) x.p
    have hfun : (fun p : Pos d => Z (0, Phase.mk x.q p) +
        g (first (Ψ (Phase.mk x.q p).q))) =
        (fun p : Pos d => Z (0, Phase.mk x.q p) + g (first (Ψ x.q))) := by
      funext p
      simp [GKEK.Phase.mk, GKEK.Phase.q]
    rw [hfun]
    have hconst : ContDiffAt ℝ 2
        (fun _ : Pos d => g (first (Ψ x.q))) x.p := contDiffAt_const
    have hlap := hZp.laplacian_add hconst
    convert hlap using 1
    simp

end GKEK.Internal.Cusp

end
