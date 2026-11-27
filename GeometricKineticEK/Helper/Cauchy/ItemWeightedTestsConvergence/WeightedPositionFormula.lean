/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Position gradient of a Gibbs weighted phase test
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-convergence): the configuration gradient of a
Gibbs weighted phase test is the product-rule expression with the potential gradient. -/
theorem gradQ_gibbsWeightedPhaseTest {d : ℕ} (W : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (sign : GKEK.GibbsTestSign) (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x : Phase d) (hW : DifferentiableAt ℝ W x.q) :
    GKEK.gradQ (fun z => GKEK.GibbsWeightedPhaseTest W ε sign φ z.2) (0, x) =
      Real.exp (sign.exponent * ham W x / ε) •
        (GKEK.gradQ (fun z => φ z.2) (0, x) +
          ((sign.exponent / ε) * φ x) • gradient W x.q) := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  let f : Pos d → ℝ := fun q => φ (Phase.mk q x.p)
  let g : Pos d → ℝ := fun q =>
    Real.exp (sign.exponent * (W q + ‖x.p‖ ^ 2 / 2) / ε)
  have hmk : ContDiff ℝ 1 (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ 1
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm ∘
        fun q : Pos d => (q, x.p))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.contDiff).comp
      (contDiff_id.prodMk contDiff_const)
  have hf : DifferentiableAt ℝ f x.q := by
    dsimp [f]
    exact (hφ.differentiable (by norm_num)).differentiableAt.comp x.q
      (hmk.differentiable (by norm_num)).differentiableAt
  have hWq : HasFDerivAt W (fderiv ℝ W x.q) x.q := hW.hasFDerivAt
  have harg : HasFDerivAt
      (fun q : Pos d => sign.exponent * (W q + ‖x.p‖ ^ 2 / 2) / ε)
      ((sign.exponent / ε) • fderiv ℝ W x.q) x.q := by
    convert (hWq.add_const (‖x.p‖ ^ 2 / 2)).const_mul (sign.exponent / ε) using 1
    · ext q
      field_simp [hεne]
  have hg' := harg.exp
  have hprod := fderiv_fun_mul hf hg'.differentiableAt
  have hval : f x.q = φ x := by
    dsimp [f]
    have hx : Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp (p := 2) x
    exact congrArg φ hx
  have hgval : g x.q = Real.exp (sign.exponent * ham W x / ε) := by
    dsimp [g]
    rw [ham]
  have hgradf : gradient f x.q = GKEK.gradQ (fun z => φ z.2) (0, x) := rfl
  have hF : (fun q : Pos d =>
      GKEK.GibbsWeightedPhaseTest W ε sign φ (Phase.mk q x.p)) =
      (fun q => f q * g q) := by
    funext q
    simp [GKEK.GibbsWeightedPhaseTest, f, g, ham, Phase.mk, Phase.q, Phase.p]
  have hderiv : fderiv ℝ (fun q : Pos d => f q * g q) x.q =
      (InnerProductSpace.toDual ℝ (Pos d))
        (Real.exp (sign.exponent * ham W x / ε) •
          (GKEK.gradQ (fun z => φ z.2) (0, x) +
            ((sign.exponent / ε) * φ x) • gradient W x.q)) := by
    ext y
    rw [hprod, hg'.fderiv]
    simp only [InnerProductSpace.toDual_apply_apply, add_apply,
      smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
    simp only [← inner_gradient_left, hgradf]
    rw [hval, ham]
    ring
  have hgrad : gradient (fun q : Pos d => f q * g q) x.q =
      Real.exp (sign.exponent * ham W x / ε) •
        (GKEK.gradQ (fun z => φ z.2) (0, x) +
          ((sign.exponent / ε) * φ x) • gradient W x.q) := by
    apply (InnerProductSpace.toDual ℝ (Pos d)).injective
    rw [toDual_gradient, hderiv]
  change gradient (fun q : Pos d =>
    GKEK.GibbsWeightedPhaseTest W ε sign φ (Phase.mk q x.p)) x.q = _
  rw [hF]
  exact hgrad

end GKEK.Internal.Cauchy

end
