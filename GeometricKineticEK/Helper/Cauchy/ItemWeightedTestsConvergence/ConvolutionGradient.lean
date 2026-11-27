/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase_q
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Gradient of a convolution of a Lipschitz potential
-/

@[expose] public noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped ContDiff Convolution NNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-convergence): convolution of a globally
Lipschitz potential is differentiable, with gradient given by convolution of its almost-everywhere
gradient. -/
theorem hasGradientAt_lipschitzPotential_convolution {d : ℕ}
    (W : Pos d → ℝ) {L : ℝ≥0} (hW : LipschitzWith L W)
    (η : Pos d → ℝ) (hη : ContDiff ℝ ∞ η) (hηcompact : HasCompactSupport η)
    (q : Pos d) :
    HasGradientAt (fun x => ∫ y, η y * W (x - y) ∂volume)
      (∫ y, η y • gradient W (q - y) ∂volume) q := by
  have hweak : TauCeti.HasWeakFDerivOn volume
      (⊤ : TopologicalSpace.Opens (Pos d)) W (fderiv ℝ W) :=
    hW.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have hWloc : LocallyIntegrable W volume := hW.continuous.locallyIntegrable
  have hfdMeas : AEStronglyMeasurable (fderiv ℝ W) volume :=
    (measurable_fderiv ℝ W).aestronglyMeasurable
  have hfdBound (x : Pos d) : ‖fderiv ℝ W x‖ ≤ (L : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ hW
  have hfdLoc : LocallyIntegrable (fderiv ℝ W) volume := by
    apply (continuous_const.locallyIntegrable :
      LocallyIntegrable (fun _ : Pos d => (L : ℝ)) volume).mono hfdMeas
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg] using hfdBound x
  have hconv :
      HasFDerivAt (W ⋆[(lsmul ℝ ℝ).flip, volume] η)
        ((fderiv ℝ W ⋆[(lsmul ℝ ℝ).flip, volume] η) q) q :=
    hweak.hasFDerivAt_convolution_right hWloc hfdLoc η hη hηcompact q
      (by intro y hy; exact Set.mem_univ _)
  have hgradValue :
      (InnerProductSpace.toDual ℝ (Pos d))
          (∫ y, η y • gradient W (q - y) ∂volume) =
        (fderiv ℝ W ⋆[(lsmul ℝ ℝ).flip, volume] η) q := by
    rw [convolution_flip, convolution_lsmul]
    calc
      (InnerProductSpace.toDual ℝ (Pos d))
          (∫ y, η y • gradient W (q - y) ∂volume) =
        (InnerProductSpace.toDual ℝ (Pos d)).toLinearIsometry
          (∫ y, η y • gradient W (q - y) ∂volume) := rfl
      _ = ∫ y, (InnerProductSpace.toDual ℝ (Pos d)).toLinearIsometry
          (η y • gradient W (q - y)) ∂volume :=
            ((InnerProductSpace.toDual ℝ (Pos d)).toLinearIsometry.integral_comp_comm _).symm
      _ = ∫ y, η y • fderiv ℝ W (q - y) ∂volume := by
        simp only [LinearIsometryEquiv.coe_toLinearIsometry, map_smul, toDual_gradient]
  have hconvGrad :
      HasGradientAt (W ⋆[(lsmul ℝ ℝ).flip, volume] η)
        (∫ y, η y • gradient W (q - y) ∂volume) q := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hconv.congr_fderiv hgradValue.symm
  have hconvFun :
      (W ⋆[(lsmul ℝ ℝ).flip, volume] η) =
        (fun x : Pos d => ∫ y, η y * W (x - y) ∂volume) := by
    funext x
    rw [convolution_flip, convolution_lsmul]
    simp only [smul_eq_mul]
  simpa only [hconvFun] using hconvGrad

end GKEK.Internal.Cauchy

end
