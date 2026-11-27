/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian

import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Momentum Laplacian of a phase mollification
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff Convolution Laplacian

namespace GKEK.Internal.Cauchy

private theorem phaseMollifier_contDiff {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollifier φ δ) := by
  have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
    hφ.1.1.comp (by fun_prop)
  change ContDiff ℝ ∞
    (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
  exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp

private theorem phaseMollify_eq_convolution {d : ℕ} (φ : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) :
    phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
  funext x
  rfl

/-- The momentum Laplacian commutes with phase mollification for integrable inputs (the spatial
algebra step in the proof of Lemma (ca:lem:commutator)). -/
theorem lapP_phaseMollify {d : ℕ} (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) (hf : Integrable f volume) (x : Phase d) :
    GKEK.lapP (fun z => phaseMollify φ δ f z.2) (0,x) =
      ∫ y, f y * GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,x-y) ∂volume := by
  classical
  let k : Phase d → ℝ := phaseMollifier φ δ
  let D₂ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    iteratedFDeriv ℝ 2 k
  let L₂ : ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin 2 => Phase d) ℝ ℝ).comp
      (ContinuousLinearMap.mul ℝ ℝ)
  let eP (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  have hkTest : GKEK.IsPhaseTest k ∧
      tsupport k ⊆ Metric.closedBall (0 : Phase d) δ.1 ∧
      ∀ y, k (-y) = k y := by
    exact phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkCont : ContDiff ℝ ∞ k := by
    exact phaseMollifier_contDiff φ hφ δ
  have hkCompact : HasCompactSupport k := hkTest.1.2
  have hρConv : phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k := by
    exact phaseMollify_eq_convolution φ δ f
  have hMollifyCont : ContDiff ℝ ∞ (phaseMollify φ δ f) := by
    rw [hρConv]
    exact hkCompact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hf.locallyIntegrable hkCont
  have hIter : iteratedFDeriv ℝ 2 (phaseMollify φ δ f) = f ⋆[L₂, volume] D₂ := by
    rw [hρConv]
    exact hkCompact.iteratedFDeriv_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hf.locallyIntegrable hkCont (n := 2) (by norm_num)
  have hD₂Cont : Continuous D₂ :=
    hkCont.continuous_iteratedFDeriv (by norm_num)
  have hD₂Compact : HasCompactSupport D₂ := hkCompact.iteratedFDeriv 2
  have hConvExists : ConvolutionExistsAt f D₂ x L₂ volume :=
    hD₂Compact.convolutionExists_right L₂ hf.locallyIntegrable hD₂Cont x
  have hScalarIntegrable (i : Fin d) : Integrable
      (fun y => f y * D₂ (x-y) ![eP i, eP i]) volume := by
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) ℝ
      ![eP i, eP i]).integrable_comp hConvExists.integrable
    simpa [L₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compContinuousMultilinearMapL_apply,
      mul_apply_eq_comp] using h
  have hEval :
      ∑ i : Fin d, (f ⋆[L₂, volume] D₂) x ![eP i, eP i] =
        ∫ y, f y * ∑ i : Fin d, D₂ (x-y) ![eP i, eP i] ∂volume := by
    calc
      _ = ∑ i : Fin d, ∫ y, f y * D₂ (x-y) ![eP i, eP i] ∂volume := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [convolution_def, ContinuousMultilinearMap.integral_apply hConvExists.integrable]
        simp [L₂, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.compContinuousMultilinearMapL_apply]
      _ = ∫ y, ∑ i : Fin d, f y * D₂ (x-y) ![eP i, eP i] ∂volume :=
        (integral_finsetSum _ fun i hi => hScalarIntegrable i).symm
      _ = ∫ y, f y * ∑ i : Fin d, D₂ (x-y) ![eP i, eP i] ∂volume := by
        congr 1
        funext y
        rw [Finset.mul_sum]
  have hMollifyC2 : ContDiff ℝ 2 (phaseMollify φ δ f) :=
    hMollifyCont.of_le (by norm_num)
  have hkC2 : ContDiff ℝ 2 k := hkCont.of_le (by norm_num)
  have hKernelLaplacian (y : Phase d) :
      GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0, x-y) =
        ∑ i : Fin d, D₂ (x-y) ![eP i, eP i] := by
    simpa [k, D₂, eP] using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv k hkC2 (x-y)
  rw [GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv _ hMollifyC2 x, hIter]
  simp_rw [hKernelLaplacian]
  exact hEval

end GKEK.Internal.Cauchy

end
