/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import TauCeti.Analysis.Calculus.FDeriv.WithLp
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenUnderGraphTangentialDirection

/-!
# Horizontal fundamental theorem of calculus over undergraphs for Gauss–Green
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Std

private abbrev GGBase (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def gaussGreenHorizontalComponent {m : ℕ} (i : Fin m)
    (Y : GKEK.Chart m → GKEK.Chart m) : GKEK.Chart m → ℝ :=
  fun z ↦ inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) (WithLp.ofLp (Y z)).2

private def gaussGreenHorizontalGraph {m : ℕ} (h : GGBase m → ℝ) : GGBase m → GKEK.Chart m :=
  fun y ↦ WithLp.toLp 2 (h y, y)

private def gaussGreenHorizontalTrace {m : ℕ} (h : GGBase m → ℝ)
    (Y : GKEK.Chart m → GKEK.Chart m) (i : Fin m) : GGBase m → ℝ :=
  fun y ↦ (fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i)) *
    gaussGreenHorizontalComponent i Y (gaussGreenHorizontalGraph h y)

private theorem gaussGreenHorizontalComponent_contDiff {m : ℕ} (i : Fin m)
    (Y : GKEK.Chart m → GKEK.Chart m) (hY : ContDiff ℝ 1 Y) :
    ContDiff ℝ 1 (gaussGreenHorizontalComponent i Y) := by
  let π : GKEK.Chart m →L[ℝ] GGBase m := WithLp.sndL 2 ℝ ℝ (GGBase m)
  let L : GKEK.Chart m →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)).comp π
  change ContDiff ℝ 1 (fun z ↦ L (Y z))
  exact ContDiff.continuousLinearMap_comp L hY

private theorem gaussGreenHorizontalComponent_hasCompactSupport {m : ℕ} (i : Fin m)
    (Y : GKEK.Chart m → GKEK.Chart m) (hYs : HasCompactSupport Y) :
    HasCompactSupport (gaussGreenHorizontalComponent i Y) := by
  let π : GKEK.Chart m →L[ℝ] GGBase m := WithLp.sndL 2 ℝ ℝ (GGBase m)
  let L : GKEK.Chart m →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)).comp π
  change HasCompactSupport (fun z ↦ L (Y z))
  apply hYs.comp_left (g := L)
  simp [L]

private theorem gaussGreenHorizontalComponent_fderiv {m : ℕ} (i : Fin m)
    (Y : GKEK.Chart m → GKEK.Chart m) (hY : ContDiff ℝ 1 Y) (z : GKEK.Chart m) :
    fderiv ℝ (gaussGreenHorizontalComponent i Y) z
        (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)) =
      inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
        (WithLp.ofLp (fderiv ℝ Y z
          (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 := by
  let π : GKEK.Chart m →L[ℝ] GGBase m := WithLp.sndL 2 ℝ ℝ (GGBase m)
  let L : GKEK.Chart m →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)).comp π
  change fderiv ℝ (L ∘ Y) z
      (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)) = _
  rw [L.fderiv_comp_left (hY.differentiable (by norm_num) z)]
  simp [L, π, ContinuousLinearMap.comp_apply, WithLp.sndL_apply]

private theorem gaussGreenHorizontalTrace_hasCompactSupport {m : ℕ}
    (h : GGBase m → ℝ)
    (Y : GKEK.Chart m → GKEK.Chart m) (hYs : HasCompactSupport Y) (i : Fin m) :
    HasCompactSupport (gaussGreenHorizontalTrace h Y i) := by
  let π : GKEK.Chart m →L[ℝ] GGBase m := WithLp.sndL 2 ℝ ℝ (GGBase m)
  let K : Set (GGBase m) := π '' tsupport Y
  have hK : IsCompact K := hYs.isCompact.image π.continuous
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyK
  have hz : gaussGreenHorizontalGraph h y ∉ tsupport Y := by
    intro hz
    apply hyK
    refine ⟨gaussGreenHorizontalGraph h y, hz, ?_⟩
    simp [π, gaussGreenHorizontalGraph, WithLp.sndL_apply]
  have hzero := image_eq_zero_of_notMem_tsupport hz
  have hcompzero : gaussGreenHorizontalComponent i Y (gaussGreenHorizontalGraph h y) = 0 := by
    simp [gaussGreenHorizontalComponent, hzero]
  exact hy (by simp [gaussGreenHorizontalTrace, hcompzero])

private theorem gaussGreenHorizontalTrace_continuous {m : ℕ}
    (h : GGBase m → ℝ) (hh : ContDiff ℝ 1 h)
    (Y : GKEK.Chart m → GKEK.Chart m) (hY : ContDiff ℝ 1 Y) (i : Fin m) :
    Continuous (gaussGreenHorizontalTrace h Y i) := by
  have hderiv : Continuous (fun y : GGBase m =>
      fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i)) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgraph : Continuous (gaussGreenHorizontalGraph h) := by
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GGBase m)).symm.continuous.comp
      (hh.continuous.prodMk continuous_id)
  have hcomponent : Continuous (gaussGreenHorizontalComponent i Y) :=
    (gaussGreenHorizontalComponent_contDiff i Y hY).continuous
  exact hderiv.mul (hcomponent.comp hgraph)

private theorem gaussGreenHorizontalPairing {m : ℕ} (h : GGBase m → ℝ)
    (y v : GGBase m) :
    (∑ i : Fin m, (fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i)) *
      inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) v) = inner ℝ (gradient h y) v := by
  have hcoeff (i : Fin m) :
      fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i) =
        inner ℝ (gradient h y) (EuclideanSpace.basisFun (Fin m) ℝ i) := by
    rw [← toDual_gradient]
    rfl
  calc
    _ = ∑ i : Fin m, inner ℝ (gradient h y) (EuclideanSpace.basisFun (Fin m) ℝ i) *
          inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) v := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcoeff]
    _ = inner ℝ (gradient h y) v :=
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_inner_mul_inner _ _

/-- A step in the proof of the divergence theorem on one-sided C¹ domains. The horizontal divergence
integral over an undergraph equals the negative pairing of the graph trace with the gradient of its
height function. -/
theorem gaussGreenUnderGraphHorizontalFTC {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (Y : GKEK.Chart m → GKEK.Chart m) (hY : ContDiff ℝ 1 Y)
    (hYs : HasCompactSupport Y) :
    (∫ z in {z : GKEK.Chart m | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2},
      ∑ i : Fin m, inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
        (WithLp.ofLp (fderiv ℝ Y z
          (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2) =
      -∫ y, inner ℝ (gradient h y)
        (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
  let D : Set (GKEK.Chart m) :=
    {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
  let v : Fin m → GKEK.Chart m := fun i =>
    WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)
  let g : Fin m → GKEK.Chart m → ℝ := fun i => gaussGreenHorizontalComponent i Y
  let R : Fin m → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun i => gaussGreenHorizontalTrace h Y i
  have hgi (i : Fin m) : ContDiff ℝ 1 (g i) := by
    exact gaussGreenHorizontalComponent_contDiff i Y hY
  have hgis (i : Fin m) : HasCompactSupport (g i) := by
    exact gaussGreenHorizontalComponent_hasCompactSupport i Y hYs
  have hRi (i : Fin m) : HasCompactSupport (R i) := by
    exact gaussGreenHorizontalTrace_hasCompactSupport h Y hYs i
  have hRiCont (i : Fin m) : Continuous (R i) :=
    gaussGreenHorizontalTrace_continuous h hh Y hY i
  have hRiInt (i : Fin m) : Integrable (R i) volume :=
    (hRiCont i).integrable_of_hasCompactSupport (hRi i)
  have hgiDerivInt (i : Fin m) :
      Integrable (fun z : GKEK.Chart m => fderiv ℝ (g i) z (v i)) volume := by
    have hc : Continuous (fun z : GKEK.Chart m => fderiv ℝ (g i) z (v i)) :=
      (hgi i).continuous_fderiv one_ne_zero |>.clm_apply (continuous_const)
    exact hc.integrable_of_hasCompactSupport ((hgis i).fderiv_apply (𝕜 := ℝ) (v i))
  have hgiDerivIntD (i : Fin m) :
      Integrable (fun z : GKEK.Chart m => fderiv ℝ (g i) z (v i))
        (volume.restrict D) :=
    (hgiDerivInt i).mono_measure Measure.restrict_le_self
  have hhorizontalFTC (i : Fin m) :
      (∫ z in D, fderiv ℝ (g i) z (v i)) = -∫ y, R i y := by
    simpa [D, R, g, v, gaussGreenHorizontalTrace,
      gaussGreenHorizontalComponent, gaussGreenHorizontalGraph] using
      (gaussGreenUnderGraphTangentialDirection h hh (g i) (hgi i) (hgis i)
        (EuclideanSpace.basisFun (Fin m) ℝ i))
  calc
    _ = ∫ z in D, ∑ i : Fin m, fderiv ℝ (g i) z (v i) := by
      apply integral_congr_ae
      filter_upwards [] with z
      apply Finset.sum_congr rfl
      intro i hi
      exact (gaussGreenHorizontalComponent_fderiv i Y hY z).symm
    _ = ∑ i : Fin m, ∫ z in D, fderiv ℝ (g i) z (v i) := by
      rw [integral_finsetSum Finset.univ (fun i hi => hgiDerivIntD i)]
    _ = ∑ i : Fin m, -∫ y, R i y := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hhorizontalFTC i
    _ = -∫ y, ∑ i : Fin m, R i y := by
      rw [integral_finsetSum Finset.univ (fun i hi => hRiInt i)]
      simp
    _ = -∫ y, inner ℝ (gradient h y)
        (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with y
      change (∑ i : Fin m, (fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i)) *
          inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
            (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) = _
      exact gaussGreenHorizontalPairing h y
        (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2

end GKEK.Internal.Std

end
