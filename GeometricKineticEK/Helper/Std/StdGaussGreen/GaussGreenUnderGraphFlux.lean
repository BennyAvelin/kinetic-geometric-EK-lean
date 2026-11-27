/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenUnderGraphAreaFlux
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenUnderGraphHorizontalFTC
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenUnderGraphVerticalFTC
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenVolumeIntegrable

/-!
# Gauss–Green flux on an undergraph
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped Gradient

namespace GKEK.Internal.Std

private abbrev GGUnderGraphBase (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def ggUnderGraphMap {m : ℕ} (h : GGUnderGraphBase m → ℝ)
    (y : GGUnderGraphBase m) : GKEK.Chart m := WithLp.toLp 2 (h y, y)

private theorem ggUnderGraphGradient_continuous {m : ℕ} (h : GGUnderGraphBase m → ℝ)
    (hh : ContDiff ℝ 1 h) : Continuous (gradient h) := by
  let T := InnerProductSpace.toDual ℝ (GGUnderGraphBase m)
  have hrepr : gradient h = fun y => T.symm (fderiv ℝ h y) := by
    funext y
    calc
      gradient h y = T.symm (T (gradient h y)) := (T.symm_apply_apply _).symm
      _ = T.symm (fderiv ℝ h y) := by rw [toDual_gradient]
  rw [hrepr]
  exact T.symm.continuous.comp (hh.continuous_fderiv (by norm_num))

private theorem ggUnderGraphMap_continuous {m : ℕ} (h : GGUnderGraphBase m → ℝ)
    (hh : ContDiff ℝ 1 h) : Continuous (ggUnderGraphMap h) := by
  let q := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GGUnderGraphBase m)
  have heq : ggUnderGraphMap h = fun y : GGUnderGraphBase m => q.symm (h y, y) := by
    funext y
    rfl
  rw [heq]
  exact q.symm.continuous.comp (hh.continuous.prodMk continuous_id)

private theorem ggUnderGraphPullback_hasCompactSupport {m : ℕ}
    (h : GGUnderGraphBase m → ℝ) (Y : GKEK.Chart m → GKEK.Chart m)
    (hYs : HasCompactSupport Y) (F : GGUnderGraphBase m → GKEK.Chart m → ℝ)
    (hFzero : ∀ y, F y 0 = 0) :
    HasCompactSupport (fun y => F y (Y (ggUnderGraphMap h y))) := by
  let π : GKEK.Chart m →L[ℝ] GGUnderGraphBase m :=
    WithLp.sndL 2 ℝ ℝ (GGUnderGraphBase m)
  let K : Set (GGUnderGraphBase m) := π '' tsupport Y
  have hK : IsCompact K := hYs.isCompact.image π.continuous
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyK
  have hz : ggUnderGraphMap h y ∉ tsupport Y := by
    intro hz
    apply hyK
    exact ⟨ggUnderGraphMap h y, hz, by simp [π, ggUnderGraphMap]⟩
  have hzero : Y (ggUnderGraphMap h y) = 0 := image_eq_zero_of_notMem_tsupport hz
  exact hy (by rw [hzero, hFzero])

private theorem ggUnderGraphTraceExpansion {m : ℕ}
    (Y : GKEK.Chart m → GKEK.Chart m) (z : GKEK.Chart m) :
    LinearMap.trace ℝ (GKEK.Chart m) (fderiv ℝ Y z).toLinearMap =
      (WithLp.ofLp (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1 +
        ∑ i : Fin m,
          inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
            (WithLp.ofLp
              (fderiv ℝ Y z (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 := by
  let b0 := OrthonormalBasis.singleton Unit ℝ
  let b1 := EuclideanSpace.basisFun (Fin m) ℝ
  let b := OrthonormalBasis.prod b0 b1
  rw [LinearMap.trace_eq_sum_inner (fderiv ℝ Y z).toLinearMap b]
  simp [b, b0, b1, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply]

private theorem ggUnderGraphVerticalPart_integrable {m : ℕ}
    (Y : GKEK.Chart m → GKEK.Chart m) (hY : ContDiff ℝ 1 Y)
    (hYs : HasCompactSupport Y) :
    Integrable (fun z : GKEK.Chart m =>
      (WithLp.ofLp
        (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1) volume := by
  let v : GKEK.Chart m := WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))
  let g : GKEK.Chart m →L[ℝ] ℝ :=
    WithLp.fstL 2 ℝ ℝ (GGUnderGraphBase m)
  have hderivcont : Continuous (fun z => fderiv ℝ Y z v) :=
    (hY.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgcont : Continuous (fun z => g (fderiv ℝ Y z v)) :=
    g.continuous.comp hderivcont
  have hgsupp : HasCompactSupport (fun z => g (fderiv ℝ Y z v)) := by
    exact (hYs.fderiv_apply (𝕜 := ℝ) v).comp_left (g := g) (by simp [g])
  have hint : Integrable (fun z => g (fderiv ℝ Y z v)) volume :=
    hgcont.integrable_of_hasCompactSupport (μ := volume) hgsupp
  simpa [g, v, WithLp.fstL_apply] using hint

private theorem ggUnderGraphHorizontalPart_integrable {m : ℕ}
    (Y : GKEK.Chart m → GKEK.Chart m) (hY : ContDiff ℝ 1 Y)
    (hYs : HasCompactSupport Y) :
    Integrable (fun z : GKEK.Chart m =>
      ∑ i : Fin m,
        inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
          (WithLp.ofLp
            (fderiv ℝ Y z (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2) volume := by
  classical
  let v : Fin m → GKEK.Chart m := fun i =>
    WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)
  let g : Fin m → GKEK.Chart m →L[ℝ] ℝ := fun i =>
    (innerSL ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)).comp
      (WithLp.sndL 2 ℝ ℝ (GGUnderGraphBase m))
  have hcont (i : Fin m) : Continuous (fun z => g i (fderiv ℝ Y z (v i))) := by
    exact (g i).continuous.comp
      ((hY.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hsupp (i : Fin m) : HasCompactSupport (fun z => g i (fderiv ℝ Y z (v i))) := by
    exact (hYs.fderiv_apply (𝕜 := ℝ) (v i)).comp_left (g := g i) (by simp [g])
  have hsumcont : Continuous (fun z => ∑ i : Fin m, g i (fderiv ℝ Y z (v i))) :=
    continuous_finsetSum Finset.univ (fun i hi => hcont i)
  have hsumsupp' : HasCompactSupport (∑ i : Fin m, fun z => g i (fderiv ℝ Y z (v i))) :=
    HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun i z => g i (fderiv ℝ Y z (v i))) (fun i hi => hsupp i)
  have hsumsupp : HasCompactSupport (fun z => ∑ i : Fin m, g i (fderiv ℝ Y z (v i))) := by
    convert hsumsupp' using 1
    funext z
    simp
  have hint : Integrable (fun z => ∑ i : Fin m, g i (fderiv ℝ Y z (v i))) volume :=
    hsumcont.integrable_of_hasCompactSupport (μ := volume) hsumsupp
  simpa [g, v, WithLp.sndL_apply] using hint

/-- The flux identity on an undergraph.

A step in the proof of the divergence theorem on one-sided C¹ domains. -/
theorem gaussGreenUnderGraphFlux {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (Y : GKEK.Chart m → GKEK.Chart m) (hY : ContDiff ℝ 1 Y)
    (hYs : HasCompactSupport Y) :
    let D : Set (GKEK.Chart m) :=
      {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
    let Γ : Set (GKEK.Chart m) :=
      {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
    let ν : GKEK.Chart m → GKEK.Chart m := fun z ↦
      ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
        WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)
    (∀ z ∈ Γ, ‖ν z‖ = 1) ∧
      IntegrableOn
        (fun z ↦ LinearMap.trace ℝ (GKEK.Chart m) (fderiv ℝ Y z).toLinearMap) D volume ∧
      IntegrableOn (fun z ↦ inner ℝ (Y z) (ν z)) Γ μHE[m] ∧
      (∫ z in D, LinearMap.trace ℝ (GKEK.Chart m) (fderiv ℝ Y z).toLinearMap) =
        (∫ z in Γ, inner ℝ (Y z) (ν z) ∂μHE[m]) := by
  let D : Set (GKEK.Chart m) :=
    {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
  let Γ : Set (GKEK.Chart m) :=
    {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
  let ν : GKEK.Chart m → GKEK.Chart m := fun z ↦
    ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
      WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)
  have harea := gaussGreenUnderGraphAreaFlux h hh Y hY.continuous hYs
  have hdiv := gaussGreenVolumeIntegrable hY hYs D
  have hvertInt := ggUnderGraphVerticalPart_integrable Y hY hYs
  have hhorInt := ggUnderGraphHorizontalPart_integrable Y hY hYs
  have htrace (z : GKEK.Chart m) :
      LinearMap.trace ℝ (GKEK.Chart m) (fderiv ℝ Y z).toLinearMap =
        (WithLp.ofLp
          (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1 +
          ∑ i : Fin m,
            inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
              (WithLp.ofLp
                (fderiv ℝ Y z
                  (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 :=
    ggUnderGraphTraceExpansion Y z
  constructor
  · intro z hz
    have hn :
        WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2) ≠ (0 : GKEK.Chart m) := by
      intro he
      have hfst := congrArg (fun q : GKEK.Chart m => (WithLp.ofLp q).1) he
      have hfst' : (1 : ℝ) = 0 := by
        simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero, Prod.fst_zero] using hfst
      norm_num at hfst'
    have hnorm :
        0 < ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖ :=
      norm_pos_iff.mpr hn
    dsimp [ν]
    calc
      ‖‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
          WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖ =
          |‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹| *
            ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ *
            ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖ := by
        rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  · refine ⟨hdiv, ?_, ?_⟩
    · simpa [Γ, ν] using harea.1
    · have htraceIntegral :
          (∫ z in D, LinearMap.trace ℝ (GKEK.Chart m) (fderiv ℝ Y z).toLinearMap) =
            (∫ z in D,
              (WithLp.ofLp
                (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1) +
              ∫ z in D,
                ∑ i : Fin m,
                  inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
                    (WithLp.ofLp
                      (fderiv ℝ Y z
                        (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 := by
          calc
            _ = ∫ z in D,
                ((WithLp.ofLp
                  (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1 +
                  ∑ i : Fin m,
                    inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
                      (WithLp.ofLp
                        (fderiv ℝ Y z
                          (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2) := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun z => htrace z
            _ = _ := integral_add hvertInt.integrableOn hhorInt.integrableOn
      calc
        _ = (∫ z in D,
              (WithLp.ofLp
                (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1) +
              ∫ z in D,
                ∑ i : Fin m,
                  inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
                    (WithLp.ofLp
                      (fderiv ℝ Y z
                        (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 :=
                htraceIntegral
        _ = (∫ y,
              (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) +
              (-∫ y,
                inner ℝ (gradient h y)
                  (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) := by
              rw [gaussGreenUnderGraphVerticalFTC h hh.continuous.measurable Y hY hYs,
                gaussGreenUnderGraphHorizontalFTC h hh Y hY hYs]
        _ = ∫ y,
              (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 -
                inner ℝ (gradient h y)
                  (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
              have hfirstcont : Continuous (fun y : GGUnderGraphBase m =>
                    (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) := by
                  exact (WithLp.fstL 2 ℝ ℝ (GGUnderGraphBase m)).continuous.comp
                    (hY.continuous.comp (ggUnderGraphMap_continuous h hh))
              have hfirstsupp : HasCompactSupport (fun y : GGUnderGraphBase m =>
                    (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) := by
                simpa only [ggUnderGraphMap] using
                  (ggUnderGraphPullback_hasCompactSupport h Y hYs
                    (fun _ z => (WithLp.ofLp z).1) (by intro y; simp))
              have hfirstInt : Integrable (fun y : GGUnderGraphBase m =>
                  (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) volume :=
                hfirstcont.integrable_of_hasCompactSupport (μ := volume) hfirstsupp
              have hsecondcont : Continuous (fun y : GGUnderGraphBase m =>
                    inner ℝ (gradient h y)
                      (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) := by
                  exact (ggUnderGraphGradient_continuous h hh).inner
                    ((WithLp.sndL 2 ℝ ℝ (GGUnderGraphBase m)).continuous.comp
                      (hY.continuous.comp (ggUnderGraphMap_continuous h hh)))
              have hsecondsupp : HasCompactSupport (fun y : GGUnderGraphBase m =>
                    inner ℝ (gradient h y)
                      (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) := by
                simpa only [ggUnderGraphMap] using
                  (ggUnderGraphPullback_hasCompactSupport h Y hYs
                    (fun y z => inner ℝ (gradient h y) (WithLp.ofLp z).2) (by intro y; simp))
              have hsecondInt : Integrable (fun y : GGUnderGraphBase m =>
                  inner ℝ (gradient h y)
                    (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) volume :=
                hsecondcont.integrable_of_hasCompactSupport (μ := volume) hsecondsupp
              calc
                _ = (∫ y, (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) -
                      ∫ y, inner ℝ (gradient h y)
                        (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
                  ring
                _ = _ := (integral_sub hfirstInt hsecondInt).symm
        _ = ∫ z in Γ, inner ℝ (Y z) (ν z) ∂μHE[m] := by
              exact harea.2

end GKEK.Internal.Std

end
