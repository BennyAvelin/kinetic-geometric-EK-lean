/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Graph
public import GeometricKineticEK.Frozen.Defs.Chart

/-!
# Gauss–Green flux on a graph
-/

@[expose] public noncomputable section

open Set MeasureTheory TauCeti

namespace GKEK.Internal.Std

private abbrev GGBase (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def gaussGreenGraph {m : ℕ} (h : GGBase m → ℝ) (y : GGBase m) : GKEK.Chart m :=
  TauCeti.normalGraphEmbedding h y

private def gaussGreenRawNormal {m : ℕ} (h : GGBase m → ℝ) (y : GGBase m) : GKEK.Chart m :=
  WithLp.toLp 2 ((1 : ℝ), -gradient h y)

private def gaussGreenUnitNormal {m : ℕ} (h : GGBase m → ℝ)
    (z : GKEK.Chart m) : GKEK.Chart m :=
  ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
    WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)

private def gaussGreenFluxPullback {m : ℕ} (h : GGBase m → ℝ)
    (Y : GKEK.Chart m → GKEK.Chart m) (y : GGBase m) : ℝ :=
  inner ℝ (Y (gaussGreenGraph h y)) (gaussGreenRawNormal h y)

private theorem gaussGreenGradient_eq_fderiv {m : ℕ} (h : GGBase m → ℝ) (y : GGBase m) :
    gradient h y = (InnerProductSpace.toDual ℝ (GGBase m)).symm (fderiv ℝ h y) := by
  calc
    gradient h y = (InnerProductSpace.toDual ℝ (GGBase m)).symm
        ((InnerProductSpace.toDual ℝ (GGBase m)) (gradient h y)) := by
      exact (InnerProductSpace.toDual ℝ (GGBase m)).symm_apply_apply _ |>.symm
    _ = (InnerProductSpace.toDual ℝ (GGBase m)).symm (fderiv ℝ h y) := by
      rw [toDual_gradient]

private theorem gaussGreenRawNormal_norm_sq {m : ℕ} (h : GGBase m → ℝ)
    (y : GGBase m) :
    ‖gaussGreenRawNormal h y‖ ^ 2 = 1 + ‖fderiv ℝ h y‖ ^ 2 := by
  have hgrad : ‖gradient h y‖ = ‖fderiv ℝ h y‖ := by
    rw [gaussGreenGradient_eq_fderiv]
    exact (InnerProductSpace.toDual ℝ (GGBase m)).symm.norm_map _
  simp [gaussGreenRawNormal, WithLp.prod_norm_sq_eq_of_L2, hgrad]

private theorem gaussGreenRawNormal_norm {m : ℕ} (h : GGBase m → ℝ)
    (y : GGBase m) :
    ‖gaussGreenRawNormal h y‖ = Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) := by
  have hsqrt : 0 ≤ Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) := Real.sqrt_nonneg _
  have hsq : ‖gaussGreenRawNormal h y‖ ^ 2 =
      (Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact gaussGreenRawNormal_norm_sq h y
  nlinarith [norm_nonneg (gaussGreenRawNormal h y)]

private theorem gaussGreenFluxPullback_continuous {m : ℕ} (h : GGBase m → ℝ)
    (hh : ContDiff ℝ 1 h) (Y : GKEK.Chart m → GKEK.Chart m) (hY : Continuous Y) :
    Continuous (gaussGreenFluxPullback h Y) := by
  let T := InnerProductSpace.toDual ℝ (GGBase m)
  have hgrad : Continuous (gradient h) := by
    have hrepr : gradient h = fun y => T.symm (fderiv ℝ h y) := by
      funext y
      exact gaussGreenGradient_eq_fderiv h y
    rw [hrepr]
    exact T.symm.continuous.comp (hh.continuous_fderiv (by norm_num))
  have hgraph : Continuous (gaussGreenGraph h) := by
    have hrepr : gaussGreenGraph h = fun y : GGBase m =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GGBase m)).symm (h y, y) := by
      funext y
      simp [gaussGreenGraph, TauCeti.normalGraphEmbedding_apply]
    rw [hrepr]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GGBase m)).symm.continuous.comp
      (hh.continuous.prodMk continuous_id)
  have hnormal : Continuous (gaussGreenRawNormal h) := by
    have hrepr : gaussGreenRawNormal h = fun y : GGBase m =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GGBase m)).symm (1, -gradient h y) := by
      funext y
      rfl
    rw [hrepr]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GGBase m)).symm.continuous.comp
      (continuous_const.prodMk hgrad.neg)
  exact (hY.comp hgraph).inner hnormal

private theorem gaussGreenFluxPullback_hasCompactSupport {m : ℕ} (h : GGBase m → ℝ)
    (Y : GKEK.Chart m → GKEK.Chart m) (hYs : HasCompactSupport Y) :
    HasCompactSupport (gaussGreenFluxPullback h Y) := by
  let π : GKEK.Chart m →L[ℝ] GGBase m := WithLp.sndL 2 ℝ ℝ (GGBase m)
  let K : Set (GGBase m) := π '' tsupport Y
  have hK : IsCompact K := hYs.isCompact.image π.continuous
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyK
  have hz : gaussGreenGraph h y ∉ tsupport Y := by
    intro hz
    apply hyK
    refine ⟨gaussGreenGraph h y, hz, ?_⟩
    simp [π, gaussGreenGraph, WithLp.sndL_apply, TauCeti.normalGraphEmbedding_snd]
  have hzero := image_eq_zero_of_notMem_tsupport hz
  exact hy (by simp [gaussGreenFluxPullback, hzero])

private theorem gaussGreenFluxPullback_integrable {m : ℕ} (h : GGBase m → ℝ)
    (hh : ContDiff ℝ 1 h) (Y : GKEK.Chart m → GKEK.Chart m) (hY : Continuous Y)
    (hYs : HasCompactSupport Y) : Integrable (gaussGreenFluxPullback h Y) volume :=
  (gaussGreenFluxPullback_continuous h hh Y hY).integrable_of_hasCompactSupport
    (gaussGreenFluxPullback_hasCompactSupport h Y hYs)

private theorem gaussGreenGraph_eq_undergraph {m : ℕ} (h : GGBase m → ℝ) :
    gaussGreenGraph h '' (Set.univ : Set (GGBase m)) =
      {z : GKEK.Chart m | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2} := by
  ext z
  constructor
  · rintro ⟨y, -, rfl⟩
    simp [gaussGreenGraph, TauCeti.normalGraphEmbedding_fst,
      TauCeti.normalGraphEmbedding_snd]
  · intro hz
    refine ⟨(WithLp.ofLp z).2, Set.mem_univ _, ?_⟩
    rw [gaussGreenGraph, TauCeti.normalGraphEmbedding_apply]
    change WithLp.toLp 2 (h (WithLp.ofLp z).2, (WithLp.ofLp z).2) = z
    rw [← WithLp.toLp_ofLp 2 z]
    exact congrArg (WithLp.toLp 2) (Prod.ext hz.symm rfl)

private theorem gaussGreenFluxPullback_expand {m : ℕ} (h : GGBase m → ℝ)
    (Y : GKEK.Chart m → GKEK.Chart m) (y : GGBase m) :
    gaussGreenFluxPullback h Y y =
      (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 -
        inner ℝ (gradient h y) (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
  simp [gaussGreenFluxPullback, gaussGreenGraph, gaussGreenRawNormal,
    TauCeti.normalGraphEmbedding_apply, WithLp.prod_inner_apply, inner_gradient_left]
  ; ring

/-- The graph-area flux identity for a compactly supported continuous field.

A step in the proof of the divergence theorem on one-sided C¹ domains, following the graph area
formula of Tau Ceti (`TauCeti/MeasureTheory/Function/AreaFormula/Graph.lean`). -/
theorem gaussGreenUnderGraphAreaFlux {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (Y : GKEK.Chart m → GKEK.Chart m) (hY : Continuous Y) (hYs : HasCompactSupport Y) :
    let Γ : Set (GKEK.Chart m) :=
      {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
    let ν : GKEK.Chart m → GKEK.Chart m := fun z ↦
      ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
        WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)
    IntegrableOn (fun z ↦ inner ℝ (Y z) (ν z)) Γ μHE[m] ∧
      (∫ y, (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 -
        inner ℝ (gradient h y) (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) =
        (∫ z in Γ, inner ℝ (Y z) (ν z) ∂μHE[m]) := by
  let Γ : Set (GKEK.Chart m) :=
    {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
  let ν : GKEK.Chart m → GKEK.Chart m := gaussGreenUnitNormal h
  let g : GKEK.Chart m → ℝ := fun z => inner ℝ (Y z) (ν z)
  have hgraph : gaussGreenGraph h '' (Set.univ : Set (GGBase m)) = Γ := by
    simpa only [Γ] using gaussGreenGraph_eq_undergraph h
  have hdiff : ∀ y ∈ (Set.univ : Set (GGBase m)), DifferentiableAt ℝ h y := by
    intro y _
    exact (hh.differentiable (by norm_num)).differentiableAt
  have hcancel (y : GGBase m) :
      Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (gaussGreenGraph h y) =
        gaussGreenFluxPullback h Y y := by
    have hnorm := gaussGreenRawNormal_norm h y
    have hnorm' : ‖WithLp.toLp 2 ((1 : ℝ), -gradient h y)‖ =
        Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) := by
      simpa [gaussGreenRawNormal] using hnorm
    simp only [g, ν, gaussGreenUnitNormal, gaussGreenGraph, gaussGreenFluxPullback,
      gaussGreenRawNormal, TauCeti.ofLp_normalGraphEmbedding]
    rw [inner_smul_right]
    simp only [smul_eq_mul]
    rw [hnorm']
    have hsqrt : 0 < Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) :=
      Real.sqrt_pos.2 (by positivity)
    field_simp
  have hpullEq :
      (fun y : GGBase m =>
        Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (gaussGreenGraph h y)) =
        gaussGreenFluxPullback h Y := funext hcancel
  have hpullInt : IntegrableOn
      (fun y : GGBase m =>
        Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (gaussGreenGraph h y))
      Set.univ volume := by
    rw [hpullEq]
    exact (gaussGreenFluxPullback_integrable h hh Y hY hYs).integrableOn
  have hareaCriterion :=
    integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
      (E := GGBase m) (φ := h) (s := Set.univ) MeasurableSet.univ hdiff g
  have hareaInt := hareaCriterion.2 hpullInt
  have hareaIntegral :=
    TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      (E := GGBase m) (φ := h) (s := Set.univ) MeasurableSet.univ hdiff g
  have hrange : Set.range (TauCeti.normalGraphEmbedding h) = Γ := by
    rw [← Set.image_univ]
    change gaussGreenGraph h '' (Set.univ : Set (GGBase m)) = Γ
    exact hgraph
  have hcancelInt :
      (∫ y in (Set.univ : Set (GGBase m)),
        Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (gaussGreenGraph h y)) =
      ∫ y, gaussGreenFluxPullback h Y y := by
    rw [hpullEq]
    simp
  have hfluxInt : IntegrableOn g Γ μHE[m] := by
    simpa [hrange, Set.image_univ, GGBase] using hareaInt
  have hidentity :
      (∫ z in Γ, g z ∂μHE[m]) = ∫ y, gaussGreenFluxPullback h Y y := by
    calc
      (∫ z in Γ, g z ∂μHE[m]) =
          ∫ y, Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (gaussGreenGraph h y) := by
        simpa [hrange, Set.image_univ, gaussGreenGraph, GGBase] using hareaIntegral
      _ = ∫ y, gaussGreenFluxPullback h Y y := by simpa using hcancelInt
  constructor
  · simpa [Γ, g, ν, gaussGreenUnitNormal] using hfluxInt
  · calc
      (∫ y, (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 -
          inner ℝ (gradient h y)
            (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) =
          ∫ y, gaussGreenFluxPullback h Y y := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y =>
          (gaussGreenFluxPullback_expand h Y y).symm
      _ = ∫ z in Γ, g z ∂μHE[m] := hidentity.symm
      _ = ∫ z in Γ, inner ℝ (Y z) (ν z) ∂μHE[m] := by
        simp [g]

end GKEK.Internal.Std

end
