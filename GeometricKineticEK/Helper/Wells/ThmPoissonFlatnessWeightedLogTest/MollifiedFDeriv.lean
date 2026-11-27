/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase_q
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # Fréchet derivatives of phase-space mollifications -/

@[expose] public noncomputable section

open ContinuousLinearMap MeasureTheory
open scoped ContDiff Convolution NNReal

namespace GKEK.Internal.Wells

set_option linter.style.haveILetI false in
private instance instWellsPoissonFDerivPhaseVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (GKEK.Phase d)) := by
  letI instWellsPoissonFDerivPhasePseudoMetrizable :
      TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
  letI instWellsPoissonFDerivPhaseInnerRegular :
      (volume : Measure (GKEK.Phase d)).InnerRegular :=
    Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
      volume
  exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume

/-- The weighted log test step in the proof of Theorem (thm:poisson-flatness): the Fréchet
derivative of a normalized bump convolution of a globally Lipschitz phase function is the
convolution of its almost-everywhere Fréchet derivative. -/
theorem poisson_fderiv_normed_convolution {d : ℕ}
    (f : GKEK.Phase d → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    (b : ContDiffBump (0 : GKEK.Phase d)) :
    fderiv ℝ (b.normed volume ⋆[lsmul ℝ ℝ, volume] f) =
      b.normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ f := by
  have hweak : TauCeti.HasWeakFDerivOn volume
      (⊤ : TopologicalSpace.Opens (GKEK.Phase d)) f (fderiv ℝ f) :=
    hf.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have hfloc : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hfdMeas : AEStronglyMeasurable (fderiv ℝ f) volume :=
    (measurable_fderiv ℝ f).aestronglyMeasurable
  have hfdBound (x : GKEK.Phase d) : ‖fderiv ℝ f x‖ ≤ (L : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ hf
  have hfdLoc : LocallyIntegrable (fderiv ℝ f) volume := by
    apply (continuous_const.locallyIntegrable :
      LocallyIntegrable (fun _ : GKEK.Phase d => (L : ℝ)) volume).mono hfdMeas
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg] using hfdBound x
  have hconv :
      fderiv ℝ (f ⋆[(lsmul ℝ ℝ).flip, volume] (b.normed volume)) =
        (fderiv ℝ f ⋆[(lsmul ℝ ℝ).flip, volume] (b.normed volume)) := by
    funext x
    exact hweak.fderiv_convolution_right hfloc hfdLoc (b.normed volume)
      b.contDiff_normed b.hasCompactSupport_normed x (by intro y hy; simp)
  rw [convolution_flip, convolution_flip] at hconv
  exact hconv

end GKEK.Internal.Wells

end
