/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgPropGlobalGeometryFiberProjection
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparison
public import GeometricKineticEK.Helper.Std.StdAreaFormula
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-! # Area-formula lower bound for every admissible cut -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GKEK.Internal.Diffusive

private noncomputable def areaFormulaLowerGraph {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → GKEK.Chart m :=
  fun y => (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
    (EuclideanSpace ℝ (Fin m))).symm (h y, y)

private theorem areaFormulaLowerGraph_contDiff {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (areaFormulaLowerGraph h) := by
  fun_prop [areaFormulaLowerGraph]

private noncomputable def areaFormulaLowerGraphParam {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin m) → GKEK.Chart m :=
  fun y => P.symm (Ψ.symm (areaFormulaLowerGraph h y))

private noncomputable def areaFormulaLowerGraphLeft {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m) :
    GKEK.Chart m → EuclideanSpace ℝ (Fin m) :=
  fun x => (WithLp.ofLp (Ψ (P x))).2

private theorem areaFormulaLowerGraphParam_left {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    areaFormulaLowerGraphLeft P Ψ (areaFormulaLowerGraphParam P Ψ h y) = y := by
  simp [areaFormulaLowerGraphLeft, areaFormulaLowerGraphParam, areaFormulaLowerGraph]

private theorem areaFormulaLowerGraphParam_contDiff {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (areaFormulaLowerGraphParam P Ψ h) := by
  have hg := areaFormulaLowerGraph_contDiff h hh
  have hΨ : ContDiff ℝ 1 (Ψ.symm : GKEK.Chart m → GKEK.Phase d) :=
    ContinuousAffineMap.contDiff Ψ.symm.toAffineIsometry.toContinuousAffineMap
  have hP : ContDiff ℝ 1 (P.symm : GKEK.Phase d → GKEK.Chart m) :=
    ContinuousLinearEquiv.contDiff _
  exact hP.comp (hΨ.comp hg)

private theorem areaFormulaLowerGraphParam_fderiv_injective {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (y : EuclideanSpace ℝ (Fin m)) :
    Function.Injective (fderiv ℝ (areaFormulaLowerGraphParam P Ψ h) y) := by
  let f := areaFormulaLowerGraphParam P Ψ h
  let g := areaFormulaLowerGraphLeft P Ψ
  have hf : DifferentiableAt ℝ f y :=
    ((areaFormulaLowerGraphParam_contDiff P Ψ h hh).contDiffAt).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ g (f y) := by
    have hP : ContDiff ℝ 1 (P : GKEK.Chart m → GKEK.Phase d) :=
      ContinuousLinearEquiv.contDiff _
    have hΨ : ContDiff ℝ 1 (Ψ : GKEK.Phase d → GKEK.Chart m) :=
      ContinuousAffineMap.contDiff Ψ.toAffineIsometry.toContinuousAffineMap
    have hproj : ContDiff ℝ 1 (fun c : GKEK.Chart m => (WithLp.ofLp c).2) := by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))
      have he : ContDiff ℝ 1 (e : GKEK.Chart m → ℝ × EuclideanSpace ℝ (Fin m)) :=
        ContinuousLinearEquiv.contDiff _
      exact (contDiff_snd : ContDiff ℝ 1
        (fun p : ℝ × EuclideanSpace ℝ (Fin m) => p.2)).comp he
    exact ((hproj.comp (hΨ.comp hP)).contDiffAt).differentiableAt (by norm_num)
  have hleft : g ∘ f = id := by
    funext x
    exact areaFormulaLowerGraphParam_left P Ψ h x
  have hderiv : (fderiv ℝ g (f y)).comp (fderiv ℝ f y) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    calc
      (fderiv ℝ g (f y)).comp (fderiv ℝ f y) = fderiv ℝ (g ∘ f) y :=
        (fderiv_comp (f := f) (g := g) (x := y) hg hf).symm
      _ = fderiv ℝ id y := congrArg (fun F => fderiv ℝ F y) hleft
      _ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := fderiv_id
  intro v w hvw
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) => L v) hderiv
  have hw := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) => L w) hderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  calc
    v = (fderiv ℝ g (f y)) ((fderiv ℝ f y) v) := hv.symm
    _ = (fderiv ℝ g (f y)) ((fderiv ℝ f y) w) := by rw [hvw]
    _ = w := hw

private noncomputable def areaFormulaLowerGraphPhaseParam {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin m) → GKEK.Phase d :=
  fun y => P (areaFormulaLowerGraphParam P Ψ h y)

private theorem areaFormulaLowerGraphPhaseParam_contDiff {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (areaFormulaLowerGraphPhaseParam P Ψ h) := by
  have hP : ContDiff ℝ 1 (P : GKEK.Chart m → GKEK.Phase d) :=
    ContinuousLinearEquiv.contDiff _
  exact hP.comp (areaFormulaLowerGraphParam_contDiff P Ψ h hh)

private theorem areaFormulaLowerGraphPhaseParam_fderiv_injective {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (y : EuclideanSpace ℝ (Fin m)) :
    Function.Injective (fderiv ℝ (areaFormulaLowerGraphPhaseParam P Ψ h) y) := by
  let f := areaFormulaLowerGraphParam P Ψ h
  let g := areaFormulaLowerGraphPhaseParam P Ψ h
  have hf : DifferentiableAt ℝ f y :=
    ((areaFormulaLowerGraphParam_contDiff P Ψ h hh).contDiffAt).differentiableAt (by norm_num)
  have hderiv : fderiv ℝ g y =
      (P : GKEK.Chart m →L[ℝ] GKEK.Phase d).comp (fderiv ℝ f y) := by
    change fderiv ℝ ((P : GKEK.Chart m →L[ℝ] GKEK.Phase d) ∘ f) y = _
    exact ContinuousLinearMap.fderiv_comp_left (f := f)
      (g := (P : GKEK.Chart m →L[ℝ] GKEK.Phase d)) hf
  intro v w hvw
  apply areaFormulaLowerGraphParam_fderiv_injective P Ψ h hh y
  have hcancel := congrArg (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart m) hvw
  rw [hderiv] at hcancel
  simpa [ContinuousLinearMap.comp_apply] using hcancel

private theorem areaFormulaLowerChartMetric_sqrt {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (D : EuclideanSpace ℝ (Fin m) →L[ℝ] GKEK.Phase d) :
    Real.sqrt (Matrix.det (fun i j : Fin m =>
      GKEK.Internal.Assembly.ekChartMetric P
        (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1)))) =
      ((P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart m).comp D).normDet := by
  let Dchart := (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart m).comp D
  have hdet := LinearMap.normDet_sq_eq_det_gram Dchart.toLinearMap
    (EuclideanSpace.basisFun (Fin m) ℝ)
  have hdet' : Dchart.normDet ^ 2 =
      (Matrix.gram ℝ (fun i : Fin m =>
        Dchart ((EuclideanSpace.basisFun (Fin m) ℝ) i))).det := by
    simpa using hdet
  have hmatrix : Matrix.det (fun i j : Fin m =>
      GKEK.Internal.Assembly.ekChartMetric P
        (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))) =
      (Matrix.gram ℝ (fun i : Fin m =>
        Dchart ((EuclideanSpace.basisFun (Fin m) ℝ) i))).det := by
    congr 1
    ext i j
    simp [Dchart, GKEK.Internal.Assembly.ekChartMetric, Matrix.gram_apply,
      EuclideanSpace.basisFun_apply]
  rw [hmatrix, ← hdet']
  simp [Dchart, Real.sqrt_sq_eq_abs, abs_of_nonneg (LinearMap.normDet_nonneg _)]

private theorem areaFormulaLower_lintegral_image {m : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → GKEK.Chart m) (T : Set (EuclideanSpace ℝ (Fin m)))
    (hT : MeasurableSet T) (hφdiff : ∀ y ∈ T, DifferentiableAt ℝ φ y)
    (hφimm : ∀ y ∈ T, Function.Injective (fderiv ℝ φ y)) (hφinj : Set.InjOn φ T)
    (w : GKEK.Chart m → ℝ≥0∞) :
    (∫⁻ x in φ '' T, w x ∂μHE[m]) =
      ∫⁻ y in T, ENNReal.ofReal (fderiv ℝ φ y).normDet * w (φ y) ∂volume := by
  simpa only [finrank_euclideanSpace_fin] using
    (TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hT hφdiff hφimm hφinj w)

private theorem areaFormulaLower_chartwiseMultiplicity
    {d m : ℕ} (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (θ : EuclideanSpace ℝ (Fin m) → GKEK.Chart m)
    (A : Set (EuclideanSpace ℝ (Fin m))) (hA : MeasurableSet A)
    (hθdiff : ∀ u ∈ A, DifferentiableAt ℝ θ u)
    (hθimm : ∀ u ∈ A, Function.Injective (fderiv ℝ θ u))
    (hθinj : Set.InjOn θ A)
    (π : GKEK.Phase d → EuclideanSpace ℝ (Fin m))
    (πext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Kπ : ℝ≥0) (hπlip : LipschitzWith Kπ πext)
    (hπeq : ∀ u ∈ A, πext u = π (P (θ u)))
    (q : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) (hq : Measurable q)
    (w : GKEK.Phase d → ℝ≥0∞)
    (hJac : ∀ u ∈ A,
      ENNReal.ofReal (fderiv ℝ πext u).normDet * q (π (P (θ u))) ≤
        ENNReal.ofReal (fderiv ℝ θ u).normDet * w (P (θ u))) :
    (∫⁻ y, ∑' u : {u : EuclideanSpace ℝ (Fin m) //
      u ∈ A ∩ πext ⁻¹' {y}}, q (πext u)
        ∂μHE[m]) ≤
      ∫⁻ x in θ '' A, w (P x) ∂μHE[m] := by
  have hqext : Measurable (fun u => q (πext u)) := hq.comp hπlip.continuous.measurable
  have hmult := hπlip.lintegral_normDet_fderiv_mul_eq_lintegral_tsum
    hA.nullMeasurableSet hqext
  have hmult' :
      (∫⁻ u in A, ENNReal.ofReal (fderiv ℝ πext u).normDet *
          q (π (P (θ u))) ∂volume) =
        ∫⁻ y, ∑' u : {u : EuclideanSpace ℝ (Fin m) //
          u ∈ A ∩ πext ⁻¹' {y}}, q (πext u) ∂μHE[m] := by
    calc
      _ = ∫⁻ u in A, ENNReal.ofReal (fderiv ℝ πext u).normDet *
            q (πext u) ∂volume := by
          apply setLIntegral_congr_fun hA
          intro u hu
          simp [hπeq u hu]
      _ = _ := by simpa only [finrank_euclideanSpace_fin] using hmult
  have hsource := areaFormulaLower_lintegral_image θ A hA hθdiff hθimm hθinj
    (fun x => w (P x))
  have hbound :
      (∫⁻ u in A, ENNReal.ofReal (fderiv ℝ πext u).normDet *
          q (π (P (θ u))) ∂volume) ≤
        ∫⁻ u in A, ENNReal.ofReal (fderiv ℝ θ u).normDet *
          w (P (θ u)) ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA] with u hu
    exact hJac u hu
  rw [← hmult']
  exact hbound.trans (le_of_eq hsource.symm)

private theorem areaFormulaLower_fderiv_eq_of_eqOnClosedBall {m : ℕ}
    {c : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    (f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hEq : ∀ x ∈ Metric.closedBall c r, g x = f x)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ Metric.ball c r)
    (hf : DifferentiableAt ℝ f u) : fderiv ℝ g u = fderiv ℝ f u := by
  have hEqNhds : g =ᶠ[𝓝 u] f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with x hx
    exact hEq x (Metric.mem_closedBall.mpr hx.le)
  exact (hf.hasFDerivAt.congr_of_eventuallyEq hEqNhds).fderiv

private theorem areaFormulaLower_exists_localGraphPatch {d m : ℕ}
    (hm : Module.finrank ℝ (GKEK.Phase d) = m + 1)
    (S T : Set (GKEK.Phase d)) (hS : GKEK.IsC1Hypersurface S hm)
    (hT : IsOpen T) (x : GKEK.Phase d) (hxS : x ∈ S) (hxT : x ∈ T) :
    ∃ Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ∃ r : ℝ,
        0 < r ∧ ContDiff ℝ 1 h ∧
        ∃ W : Set (GKEK.Phase d), IsOpen W ∧ x ∈ W ∧ W ⊆ T ∧
          (∀ z ∈ S, z ∈ W → ∃ y ∈ Metric.ball ((WithLp.ofLp (Ψ x)).2) r,
            z = Ψ.symm (areaFormulaLowerGraph h y)) ∧
          (∀ y ∈ Metric.closedBall ((WithLp.ofLp (Ψ x)).2) r,
            Ψ.symm (areaFormulaLowerGraph h y) ∈ T) ∧
          (∀ y ∈ Metric.closedBall ((WithLp.ofLp (Ψ x)).2) r,
            Ψ.symm (areaFormulaLowerGraph h y) ∈ S) := by
  classical
  rcases hS.2 x hxS with ⟨Ψ, h, hh, V, hV, hgraph⟩
  let y₀ : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp (Ψ x)).2
  have hcoord : (WithLp.ofLp (Ψ x)).1 = h y₀ := by
    exact (hgraph x (mem_of_mem_nhds hV)) |>.mp hxS
  have hgraphAt : Ψ.symm (areaFormulaLowerGraph h y₀) = x := by
    apply Ψ.injective
    rw [Ψ.apply_symm_apply]
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin m))).injective
    change (h y₀, y₀) = WithLp.ofLp (Ψ x)
    exact Prod.ext hcoord.symm (by rfl)
  let γ : EuclideanSpace ℝ (Fin m) → GKEK.Phase d :=
    fun y => Ψ.symm (areaFormulaLowerGraph h y)
  have hγcont : Continuous γ := by
    have hgraphCont : Continuous (areaFormulaLowerGraph h) :=
      (areaFormulaLowerGraph_contDiff h hh).continuous
    exact Ψ.symm.continuous.comp hgraphCont
  have hVT : V ∩ T ∈ 𝓝 x := inter_mem hV (hT.mem_nhds hxT)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hVT
  have hγpre : IsOpen (γ ⁻¹' Metric.ball x δ₁) := Metric.isOpen_ball.preimage hγcont
  have hy₀ : y₀ ∈ γ ⁻¹' Metric.ball x δ₁ := by
    change Ψ.symm (areaFormulaLowerGraph h y₀) ∈ Metric.ball x δ₁
    rw [hgraphAt]
    exact Metric.mem_ball_self hδ₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hγpre.mem_nhds hy₀)
  let r : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let W : Set (GKEK.Phase d) := Metric.ball x r
  have hWopen : IsOpen W := Metric.isOpen_ball
  have hxW : x ∈ W := Metric.mem_ball_self hr
  have hWsub : W ⊆ T := by
    intro z hz
    have hz' : z ∈ Metric.ball x δ₁ := by
      rw [Metric.mem_ball] at hz ⊢
      dsimp [r] at hz
      linarith [min_le_left (δ₁ / 2) (δ₂ / 2)]
    exact (hball₁ hz').2
  have hparamSmall : ∀ y ∈ Metric.closedBall y₀ r, γ y ∈ T := by
    intro y hy
    have hy' : y ∈ Metric.ball y₀ δ₂ := by
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]
      dsimp [r] at hy
      have hle : r ≤ δ₂ / 2 := min_le_right _ _
      have : dist y y₀ ≤ δ₂ / 2 := by linarith
      linarith
    exact (hball₁ (hball₂ hy')).2
  have hparamSurface : ∀ y ∈ Metric.closedBall y₀ r, γ y ∈ S := by
    intro y hy
    have hy' : y ∈ Metric.ball y₀ δ₂ := by
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]
      dsimp [r] at hy
      have hle : r ≤ δ₂ / 2 := min_le_right _ _
      have : dist y y₀ ≤ δ₂ / 2 := by linarith
      linarith
    have hlocal : γ y ∈ V := (hball₁ (hball₂ hy')).1
    have hcoordγ : (WithLp.ofLp (Ψ (γ y))).1 = h ((WithLp.ofLp (Ψ (γ y))).2) := by
      simp [γ, areaFormulaLowerGraph]
    exact (hgraph (γ y) hlocal).mpr hcoordγ
  refine ⟨Ψ, h, r, hr, hh, W, hWopen, hxW, hWsub, ?_, hparamSmall, hparamSurface⟩
  intro z hzS hzW
  let c : GKEK.Chart m := Ψ z
  let y : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp c).2
  have hdist : dist c (Ψ x) = dist z x := Ψ.isometry.dist_eq z x
  have hyDist : dist y y₀ ≤ dist c (Ψ x) := by
    rw [dist_eq_norm]
    have hle := WithLp.norm_snd_le (p := 2) (α := ℝ)
      (β := EuclideanSpace ℝ (Fin m)) (c - Ψ x)
    simpa [c, y, y₀, dist_eq_norm] using hle
  have hyball : y ∈ Metric.ball y₀ r := by
    rw [Metric.mem_ball]
    have hzw : dist z x < r := by simpa [W, Metric.mem_ball] using hzW
    exact lt_of_le_of_lt (hyDist.trans_eq hdist) hzw
  have hzV : z ∈ V := by
    have hzδ : z ∈ Metric.ball x δ₁ := by
      rw [Metric.mem_ball] at hzW ⊢
      dsimp [W, r] at hzW
      linarith [min_le_left (δ₁ / 2) (δ₂ / 2)]
    exact (hball₁ hzδ).1
  have hcoordz : (WithLp.ofLp c).1 = h y := (hgraph z hzV).mp hzS
  refine ⟨y, ?_, ?_⟩
  · exact hyball
  · apply Ψ.injective
    rw [Ψ.apply_symm_apply]
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin m))).injective
    change WithLp.ofLp c = (h y, y)
    exact Prod.ext hcoordz (by rfl)

private theorem areaFormulaLower_finiteGraphCover {d m : ℕ}
    (hm : Module.finrank ℝ (GKEK.Phase d) = m + 1)
    (S T : Set (GKEK.Phase d)) (hS : GKEK.IsC1Hypersurface S hm)
    (hT : IsOpen T) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hKS : K ⊆ S) (hKT : K ⊆ T) :
    ∃ n : ℕ, ∃ Ψ : Fin n → GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : Fin n → EuclideanSpace ℝ (Fin m) → ℝ,
      ∃ r : Fin n → ℝ, ∃ y₀ : Fin n → EuclideanSpace ℝ (Fin m),
      ∃ W : Fin n → Set (GKEK.Phase d),
        (∀ i, 0 < r i ∧ ContDiff ℝ 1 (h i) ∧ IsOpen (W i) ∧
          (∀ z ∈ S, z ∈ W i → ∃ y ∈ Metric.ball (y₀ i) (r i),
            z = (Ψ i).symm (areaFormulaLowerGraph (h i) y)) ∧
          (∀ y ∈ Metric.closedBall (y₀ i) (r i),
            (Ψ i).symm (areaFormulaLowerGraph (h i) y) ∈ T ∧
              (Ψ i).symm (areaFormulaLowerGraph (h i) y) ∈ S)) ∧
        K ⊆ ⋃ i, W i := by
  classical
  let X : Type := {x : GKEK.Phase d // x ∈ K}
  let patchExists (x : X) : Prop :=
    ∃ Ψ : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ∃ r : ℝ,
        0 < r ∧ ContDiff ℝ 1 h ∧
        ∃ W : Set (GKEK.Phase d), IsOpen W ∧ x.1 ∈ W ∧ W ⊆ T ∧
          (∀ z ∈ S, z ∈ W → ∃ y ∈ Metric.ball ((WithLp.ofLp (Ψ x.1)).2) r,
            z = Ψ.symm (areaFormulaLowerGraph h y)) ∧
          (∀ y ∈ Metric.closedBall ((WithLp.ofLp (Ψ x.1)).2) r,
            Ψ.symm (areaFormulaLowerGraph h y) ∈ T) ∧
          (∀ y ∈ Metric.closedBall ((WithLp.ofLp (Ψ x.1)).2) r,
            Ψ.symm (areaFormulaLowerGraph h y) ∈ S)
  have hpatch (x : X) : patchExists x := by
    exact areaFormulaLower_exists_localGraphPatch hm S T hS hT x.1
      (hKS x.2) (hKT x.2)
  choose Ψ h r hr hh W hWo hxW hWsub hrepr hparamT hparamS using hpatch
  let y₀ (x : X) : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp ((Ψ x) x.1)).2
  have hcover : K ⊆ ⋃ x : X, W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hWo hcover
  let areaFormulaLowerFiniteCoverFintype : Fintype t := Finset.fintypeCoeSort t
  let n := @Fintype.card t areaFormulaLowerFiniteCoverFintype
  let e : Fin n ≃ t := (@Fintype.equivFin t areaFormulaLowerFiniteCoverFintype).symm
  refine ⟨n, Ψ ∘ (fun i => (e i).1), h ∘ (fun i => (e i).1),
    r ∘ (fun i => (e i).1), y₀ ∘ (fun i => (e i).1),
    W ∘ (fun i => (e i).1), ?_, ?_⟩
  · intro i
    refine ⟨hr (e i).1, hh (e i).1, hWo (e i).1, ?_, ?_⟩
    · intro z hzS hzW
      simpa [y₀] using hrepr (e i).1 z hzS hzW
    · intro y hy
      exact ⟨hparamT (e i).1 y hy, hparamS (e i).1 y hy⟩
  · intro x hx
    rcases mem_iUnion.mp (ht hx) with ⟨x', hx'⟩
    rcases mem_iUnion.mp hx' with ⟨hi, hiW⟩
    exact mem_iUnion.mpr ⟨e.symm ⟨x', hi⟩, by simpa [e] using hiW⟩

private theorem areaFormulaLower_disjointFiniteOpenCover
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (n : ℕ) (K : Set E) (W : Fin n → Set E) (hKm : MeasurableSet K)
    (hWo : ∀ i, IsOpen (W i)) (hcover : K ⊆ ⋃ i, W i) :
    ∃ A : Fin n → Set E,
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ K ∩ W i) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ K = ⋃ i, A i := by
  classical
  let earlier (i : Fin n) : Set E := ⋃ j, if j.val < i.val then W j else ∅
  let A (i : Fin n) : Set E := (K ∩ W i) \ earlier i
  have hearlierOpen (i : Fin n) : IsOpen (earlier i) := by
    apply isOpen_iUnion
    intro j
    by_cases hji : j.val < i.val
    · simpa [earlier, hji] using hWo j
    · simp [hji]
  have hAm (i : Fin n) : MeasurableSet (A i) := by
    exact (hKm.inter (hWo i).measurableSet).diff (hearlierOpen i).measurableSet
  have hAsub (i : Fin n) : A i ⊆ K ∩ W i := by
    intro x hx
    exact hx.1
  have hAdisj (i j : Fin n) (hij : i ≠ j) : Disjoint (A i) (A j) := by
    wlog hlt : i.val < j.val generalizing i j
    · have hgt : j.val < i.val := lt_of_le_of_ne (le_of_not_gt hlt) (by
        intro heq
        exact hij (Fin.ext heq.symm))
      exact (this j i hij.symm hgt).symm
    apply disjoint_left.mpr
    intro x hxi hxj
    have hxiW : x ∈ W i := hxi.1.2
    have hxjEarlier : x ∉ earlier j := hxj.2
    have : x ∈ earlier j := by
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      simp [hlt, hxiW]
    exact hxjEarlier this
  have hKsub : K ⊆ ⋃ i, A i := by
    intro x hxK
    have hnonempty : (Finset.univ.filter fun i : Fin n => x ∈ W i).Nonempty := by
      rcases mem_iUnion.mp (hcover hxK) with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let J : Finset (Fin n) := Finset.univ.filter fun i => x ∈ W i
    let i₀ : Fin n := J.min' hnonempty
    have hi₀J : i₀ ∈ J := Finset.min'_mem J hnonempty
    have hi₀W : x ∈ W i₀ := (Finset.mem_filter.mp hi₀J).2
    have hxEarlier : x ∉ earlier i₀ := by
      intro hxE
      rcases mem_iUnion.mp hxE with ⟨j, hj⟩
      have hjlt : j.val < i₀.val := by
        by_cases hji : j.val < i₀.val
        · exact hji
        · simp [hji] at hj
      have hjW : x ∈ W j := by
        by_cases hji : j.val < i₀.val
        · simpa [earlier, hji] using hj
        · simp [hji] at hj
      have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjW⟩
      have hmin : J.min' hnonempty ≤ j := Finset.min'_le J j hjJ
      exact (not_le_of_gt hjlt) hmin
    exact mem_iUnion.mpr ⟨i₀, ⟨⟨hxK, hi₀W⟩, hxEarlier⟩⟩
  refine ⟨A, fun i => ⟨hAm i, hAsub i⟩, hAdisj, ?_⟩
  apply subset_antisymm
  · exact hKsub
  · exact iUnion_subset fun i x hx => hx.1.1

private def areaFormulaLowerOmegaExtension (omegaMod : ℝ → ℝ) (r0 : ℝ) : ℝ → ℝ :=
  fun t => omegaMod (max 0 (min t r0))

private theorem areaFormulaLowerOmegaExtension_mono (omegaMod : ℝ → ℝ) (r0 : ℝ)
    (hr0 : 0 < r0) (hmono : MonotoneOn omegaMod (Icc 0 r0)) :
    Monotone (areaFormulaLowerOmegaExtension omegaMod r0) := by
  have hclip : Monotone (fun t : ℝ => max 0 (min t r0)) :=
    monotone_const.max (monotone_id.min monotone_const)
  intro a b hab
  apply hmono
  · exact ⟨le_max_left _ _, max_le hr0.le (min_le_right _ _)⟩
  · exact ⟨le_max_left _ _, max_le hr0.le (min_le_right _ _)⟩
  · exact hclip hab

private theorem areaFormulaLowerOmegaExtension_eq (omegaMod : ℝ → ℝ) (r0 t : ℝ)
    (ht : t ∈ Icc 0 r0) : areaFormulaLowerOmegaExtension omegaMod r0 t = omegaMod t := by
  simp [areaFormulaLowerOmegaExtension, max_eq_right_iff.mpr ht.1,
    min_eq_left_iff.mpr ht.2]

/-- The area formula lower step in the proof of Proposition (cg:prop:global-geometry): the
transverse Gibbs weight with the modulus correction is asymptotic to the uncorrected transverse
profile integral. -/
theorem areaFormulaLower_transverseLimit {m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (omegaMod : ℝ → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin m))) (r0 rstar rtilde : ℝ)
    (hr0 : 0 < r0) (hrstar : 0 < rstar) (h4r : 4 * rstar < r0)
    (hrtilde : 0 < rtilde) (hrtildeStar : rtilde < rstar)
    (hGconv : ConvexOn ℝ Set.univ G) (hGnonneg : ∀ y, 0 ≤ G y)
    (hGzero : G 0 = 0) (hGBounded : Bornology.IsBounded {y | G y < r0})
    (hωmono : MonotoneOn omegaMod (Icc 0 r0))
    (hωbounds : ∀ t ∈ Icc 0 (4 * rstar), 0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8)
    (hωlimit : Tendsto (fun t : ℝ => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hY : Y = {y | G y < rtilde}) :
    Tendsto
      (fun ε : ℝ => (∫ y in Y, Real.exp (-(G y + omegaMod (G y)) / ε)) /
        transverseProfileIntegral G Y ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < rtilde}
  let V : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < r0}
  let omegaBar : ℝ → ℝ := areaFormulaLowerOmegaExtension omegaMod r0
  let R : EuclideanSpace ℝ (Fin m) → ℝ := fun y => omegaBar (G y)
  have htilde0 : rtilde < r0 := by nlinarith [h4r, hrtildeStar]
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hKopen : IsOpen K := by
    simpa [K] using isOpen_lt hGcont continuous_const
  have hVopen : IsOpen V := by
    simpa [V] using isOpen_lt hGcont continuous_const
  have hKbounded : Bornology.IsBounded K := by
    apply hGBounded.subset
    intro y hy
    change G y < rtilde at hy
    exact lt_trans hy htilde0
  have hKconvex : Convex ℝ K := by
    simpa [K] using hGconv.quasiconvexOn.convex_lt rtilde
  have hVconvex : Convex ℝ V := by
    simpa [V] using hGconv.quasiconvexOn.convex_lt r0
  have hKzero : (0 : EuclideanSpace ℝ (Fin m)) ∈ K := by
    change G 0 < rtilde
    rw [hGzero]
    exact hrtilde
  have hKclosure : closure K ⊆ V := by
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin m) | G y ≤ rtilde} :=
      isClosed_le hGcont continuous_const
    have hsub : K ⊆ {y : EuclideanSpace ℝ (Fin m) | G y ≤ rtilde} := by
      intro y hy
      change G y < rtilde at hy
      exact le_of_lt hy
    have hcl : closure K ⊆ {y : EuclideanSpace ℝ (Fin m) | G y ≤ rtilde} :=
      closure_minimal hsub hclosed
    intro y hy
    have hy' : G y ≤ rtilde := hcl hy
    exact lt_of_le_of_lt hy' (by linarith [h4r, hrtildeStar])
  have hGV : ConvexOn ℝ V G := hGconv.subset (Set.subset_univ V) hVconvex
  have hGnonnegV : ∀ y ∈ V, 0 ≤ G y := fun y _ => hGnonneg y
  have hωbarMono : Monotone omegaBar :=
    areaFormulaLowerOmegaExtension_mono omegaMod r0 hr0 hωmono
  have hωbarMeas : Measurable omegaBar := hωbarMono.measurable
  have hRmeas : AEStronglyMeasurable R (volume.restrict K) := by
    have hmeas : Measurable R := by
      dsimp [R]
      exact hωbarMeas.comp hGcont.measurable
    exact hmeas.aestronglyMeasurable
  have hRbound : ∀ y ∈ K, |R y| ≤ G y / 8 := by
    intro y hy
    change G y < rtilde at hy
    have hy0 : 0 ≤ G y := hGnonneg y
    have hyr0 : G y ∈ Icc 0 r0 :=
      ⟨hy0, le_of_lt (lt_trans hy htilde0)⟩
    have hω := hωbounds (G y) ⟨hy0, le_of_lt (lt_trans hy (by nlinarith [hrtildeStar]))⟩
    have heq : omegaBar (G y) = omegaMod (G y) := by
      simpa [omegaBar] using areaFormulaLowerOmegaExtension_eq omegaMod r0 (G y) hyr0
    change |omegaBar (G y)| ≤ G y / 8
    rw [heq, abs_of_nonneg hω.1]
    exact hω.2
  have hωzero : omegaMod 0 = 0 := by
    have hI : (0 : ℝ) ∈ Icc 0 (4 * rstar) := by
      constructor
      · norm_num
      · positivity
    have h := hωbounds 0 hI
    linarith
  have hRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧
      ∀ y ∈ K, G y ≤ tδ → |R y| ≤ δ * G y := by
    intro δ hδ
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), omegaMod t / t < δ :=
      (tendsto_order.1 hωlimit).2 δ hδ
    obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
    refine ⟨u / 2, div_pos hu (by norm_num), ?_⟩
    intro y hy hybound
    change G y < rtilde at hy
    have hy0 : 0 ≤ G y := hGnonneg y
    have hyr0 : G y ∈ Icc 0 r0 :=
      ⟨hy0, le_of_lt (lt_trans hy htilde0)⟩
    by_cases hyzero : G y = 0
    · change |omegaBar (G y)| ≤ δ * G y
      have heq : omegaBar (G y) = omegaMod (G y) := by
        simpa [omegaBar] using areaFormulaLowerOmegaExtension_eq omegaMod r0 (G y) hyr0
      rw [heq, hyzero, hωzero]
      simp
    · have hypos : 0 < G y := lt_of_le_of_ne hy0 (Ne.symm hyzero)
      have hyu : G y < u := by linarith [hybound, hu]
      have hratio : omegaMod (G y) / G y < δ := hIoo ⟨hypos, hyu⟩
      have hω := hωbounds (G y) ⟨hy0, le_of_lt (lt_trans hy (by nlinarith [hrtildeStar]))⟩
      have heq : omegaBar (G y) = omegaMod (G y) := by
        simpa [omegaBar] using areaFormulaLowerOmegaExtension_eq omegaMod r0 (G y) hyr0
      have habs : |omegaBar (G y)| = omegaMod (G y) := by
        rw [heq, abs_of_nonneg hω.1]
      rw [habs]
      exact ((div_lt_iff₀ hypos).1 hratio).le
  obtain ⟨c, ε₀, hc, hε₀, hmass, hfixed⟩ :=
    GKEK.Internal.Diffusive.fixedComparison K V hKopen hKbounded hKconvex hKzero
      hVopen hKclosure hVconvex G hGV hGnonnegV hGzero
  let Z : ℝ → ℝ := fun ε => ∫ y in K, Real.exp (-G y / ε)
  let θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun ε y => Real.exp (-R y / ε)
  let err : ℝ → ℝ := fun ε =>
    (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε +
      (∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε)) / Z ε
  have hfixed' := hfixed R hRmeas hRbound hRsmall
  have hresult : (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
      Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Z, θ, err] using hfixed'
  let eta : ℝ → ℝ := fun ε => |err ε|
  have heta : Tendsto eta (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [eta] using hresult.2.abs
  let N : ℝ → ℝ := fun ε => ∫ y in K, Real.exp (-(G y + omegaBar (G y)) / ε)
  let ratio : ℝ → ℝ := fun ε => N ε / Z ε
  have hratio : Tendsto ratio (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hZ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε := hresult.1
    have hfirst : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 ≤ (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε := by
      filter_upwards [hZ] with ε hε
      positivity
    have hsecond : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 ≤ (∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε)) / Z ε := by
      filter_upwards [hZ, self_mem_nhdsWithin] with ε hZε hε
      have hbase : ∀ y ∈ K, 0 ≤ Real.exp (-G y / ε) := fun y _ => le_of_lt (Real.exp_pos _)
      have htheta : ∀ y ∈ K, 0 < θ ε y := fun y _ => Real.exp_pos _
      have hpoint : ∀ y ∈ K, 0 ≤ (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε) := by
        intro y hy
        have ht := htheta y hy
        have hsq : 0 ≤ (θ ε y - 1) ^ 2 := sq_nonneg _
        have hsum : 0 ≤ θ ε y + (θ ε y)⁻¹ - 2 := by
          rw [show θ ε y + (θ ε y)⁻¹ - 2 = ((θ ε y - 1) ^ 2) / θ ε y by
            field_simp
            ring]
          exact div_nonneg hsq ht.le
        exact mul_nonneg hsum (hbase y hy)
      have hInt : IntegrableOn
          (fun y => (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε)) K volume := by
        have hYfinite : volume K < ⊤ := hKbounded.measure_lt_top
        have hmeas : AEStronglyMeasurable
            (fun y => (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε))
            (volume.restrict K) := by
          have hωm : Measurable (fun y => omegaBar (G y)) := hωbarMeas.comp hGcont.measurable
          have hθm : Measurable (θ ε) := by
            dsimp [θ, R]
            exact Real.continuous_exp.measurable.comp (hωm.neg.div_const ε)
          have hbaseM : Measurable (fun y => Real.exp (-G y / ε)) := by
            exact Real.continuous_exp.measurable.comp (hGcont.neg.div_const ε).measurable
          exact (((hθm.add (hθm.inv)).sub measurable_const).mul hbaseM).aestronglyMeasurable
        apply IntegrableOn.of_bound hYfinite.lt_top hmeas (Real.exp (rtilde / (4 * ε)) + 3)
        filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
        have hyG : 0 ≤ G y ∧ G y < rtilde := by
          constructor
          · exact hGnonneg y
          · change G y < rtilde at hy
            exact hy
        have hω : 0 ≤ omegaBar (G y) ∧ omegaBar (G y) ≤ G y / 8 := by
          have hy0 : G y ∈ Icc 0 r0 :=
            ⟨hyG.1, le_of_lt (lt_trans hyG.2 htilde0)⟩
          have hω' := hωbounds (G y)
            ⟨hyG.1, le_of_lt (lt_trans hyG.2 (by nlinarith [hrtildeStar]))⟩
          have heq := areaFormulaLowerOmegaExtension_eq omegaMod r0 (G y) hy0
          change 0 ≤ areaFormulaLowerOmegaExtension omegaMod r0 (G y) ∧
            areaFormulaLowerOmegaExtension omegaMod r0 (G y) ≤ G y / 8
          rw [heq]
          exact hω'
        have hθle : θ ε y ≤ 1 := by
          dsimp [θ, R]
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [hω.1]) hε.le
        have hθinv : (θ ε y)⁻¹ ≤ Real.exp (rtilde / (8 * ε)) := by
          change (Real.exp (-omegaBar (G y) / ε))⁻¹ ≤ Real.exp (rtilde / (8 * ε))
          have hexp : (Real.exp (-omegaBar (G y) / ε))⁻¹ =
              Real.exp (omegaBar (G y) / ε) := by
            rw [show -omegaBar (G y) / ε = -(omegaBar (G y) / ε) by ring]
            rw [Real.exp_neg]
            simp
          rw [hexp]
          apply Real.exp_le_exp.mpr
          have hnum : omegaBar (G y) ≤ rtilde / 8 := by nlinarith [hω.2, hyG.2]
          calc
            omegaBar (G y) / ε ≤ (rtilde / 8) / ε := div_le_div_of_nonneg_right hnum hε.le
            _ = rtilde / (8 * ε) := by ring
        have hbasele : Real.exp (-G y / ε) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [hyG.1]) hε.le
        have hθnonneg : 0 ≤ θ ε y := le_of_lt (htheta y (by change G y < rtilde at hy; exact hy))
        have hinner : |θ ε y + (θ ε y)⁻¹ - 2| ≤ θ ε y + (θ ε y)⁻¹ + 2 := by
          rw [abs_le]
          constructor <;> nlinarith [hθnonneg, inv_nonneg.mpr hθnonneg]
        have hbound : |(θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε)| ≤
            Real.exp (rtilde / (4 * ε)) + 3 := by
          rw [abs_mul, abs_of_nonneg (hbase y (by change G y < rtilde at hy; exact hy))]
          calc
            |θ ε y + (θ ε y)⁻¹ - 2| * Real.exp (-G y / ε)
                ≤ θ ε y + (θ ε y)⁻¹ + 2 := by
                    have hfactor : 0 ≤ θ ε y + (θ ε y)⁻¹ + 2 := by positivity
                    calc
                      _ ≤ (θ ε y + (θ ε y)⁻¹ + 2) * Real.exp (-G y / ε) :=
                        mul_le_mul_of_nonneg_right hinner (le_of_lt (Real.exp_pos _))
                      _ ≤ θ ε y + (θ ε y)⁻¹ + 2 := mul_le_of_le_one_right hfactor hbasele
            _ ≤ 1 + Real.exp (rtilde / (8 * ε)) + 2 := by
              nlinarith [hθle, hθinv,
                inv_nonneg.mpr (le_of_lt (htheta y (by change G y < rtilde at hy; exact hy)))]
            _ ≤ Real.exp (rtilde / (4 * ε)) + 3 := by
              have harg0 : rtilde / 8 ≤ rtilde / 4 := by nlinarith [hrtilde]
              have harg : rtilde / (8 * ε) ≤ rtilde / (4 * ε) := by
                calc
                  rtilde / (8 * ε) = (rtilde / 8) / ε := by ring
                  _ ≤ (rtilde / 4) / ε := div_le_div_of_nonneg_right harg0 hε.le
                  _ = rtilde / (4 * ε) := by ring
              have hexple := Real.exp_le_exp.mpr harg
              linarith
        exact hbound
      have hIntNonneg : 0 ≤ ∫ y in K,
          (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε) := by
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
        exact hpoint y hy
      exact div_nonneg hIntNonneg hZε.le
    have hsumabs : Tendsto (fun ε => |err ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) := heta
    have hfirstle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε ≤ |err ε| := by
      filter_upwards [hZ, hsecond] with ε hZε hsec
      dsimp [err]
      have hfirst0 : 0 ≤ (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε := by positivity
      have hadd : 0 ≤ (∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε)) / Z ε := hsec
      calc
        (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε ≤
            (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε +
              (∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε)) / Z ε :=
          le_add_of_nonneg_right hadd
        _ = |(∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε +
              (∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε)) / Z ε| :=
          (abs_of_nonneg (add_nonneg hfirst0 hadd)).symm
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |ratio ε - 1| ≤
          (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε := by
      filter_upwards [hZ, hfirstle, self_mem_nhdsWithin] with ε hZε hfirst hε
      have hbaseInt : IntegrableOn (fun y => Real.exp (-G y / ε)) K volume := by
        have hfinite : volume K < ⊤ := hKbounded.measure_lt_top
        have hmeas : AEStronglyMeasurable (fun y => Real.exp (-G y / ε))
            (volume.restrict K) :=
          (Real.continuous_exp.measurable.comp
            (hGcont.neg.div_const ε).measurable).aestronglyMeasurable
        apply IntegrableOn.of_bound hfinite.lt_top hmeas 1
        filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
        have hyG : 0 ≤ G y := hGnonneg y
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      have hthetaMeas : Measurable (θ ε) := by
        dsimp [θ, R]
        exact Real.continuous_exp.measurable.comp
          ((hωbarMeas.comp hGcont.measurable).neg.div_const ε)
      have hthetaBound : ∀ y ∈ K, 0 ≤ θ ε y ∧ θ ε y ≤ 1 := by
        intro y hy
        have hy0 : 0 ≤ G y := hGnonneg y
        have hylt : G y < rtilde := by simpa [K] using hy
        have hω : 0 ≤ omegaBar (G y) := by
          have hω' := hωbounds (G y) ⟨hy0, le_of_lt (lt_trans hylt (by nlinarith [hrtildeStar]))⟩
          have heq := areaFormulaLowerOmegaExtension_eq omegaMod r0 (G y)
            ⟨hy0, le_of_lt (lt_trans hylt htilde0)⟩
          change 0 ≤ areaFormulaLowerOmegaExtension omegaMod r0 (G y)
          rw [heq]
          exact hω'.1
        constructor
        · exact le_of_lt (Real.exp_pos _)
        · dsimp [θ, R]
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      have hdiffInt : IntegrableOn (fun y => (θ ε y - 1) * Real.exp (-G y / ε)) K volume := by
        have hfinite : volume K < ⊤ := hKbounded.measure_lt_top
        have hmeas : AEStronglyMeasurable
            (fun y => (θ ε y - 1) * Real.exp (-G y / ε)) (volume.restrict K) :=
          ((hthetaMeas.sub measurable_const).mul
            (Real.continuous_exp.measurable.comp
              (hGcont.neg.div_const ε).measurable)).aestronglyMeasurable
        apply IntegrableOn.of_bound hfinite.lt_top hmeas 1
        filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
        have hyθ := hthetaBound y (by simpa [K] using hy)
        have hbase : 0 ≤ Real.exp (-G y / ε) ∧ Real.exp (-G y / ε) ≤ 1 := by
          have hyG := hGnonneg y
          constructor
          · positivity
          · rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
        have hdiff : |θ ε y - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbase.1]
        calc
          |θ ε y - 1| * Real.exp (-G y / ε) ≤ 1 * 1 :=
            mul_le_mul hdiff hbase.2 (by positivity) (by norm_num)
          _ = 1 := by norm_num
      have hprodInt : IntegrableOn (fun y => θ ε y * Real.exp (-G y / ε)) K volume := by
        have hfinite : volume K < ⊤ := hKbounded.measure_lt_top
        have hmeas : AEStronglyMeasurable
            (fun y => θ ε y * Real.exp (-G y / ε)) (volume.restrict K) :=
          (hthetaMeas.mul
            (Real.continuous_exp.measurable.comp
              (hGcont.neg.div_const ε).measurable)).aestronglyMeasurable
        apply IntegrableOn.of_bound hfinite.lt_top hmeas 1
        filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
        have hyθ := hthetaBound y (by simpa [K] using hy)
        have hyG := hGnonneg y
        have hbase : 0 ≤ Real.exp (-G y / ε) ∧ Real.exp (-G y / ε) ≤ 1 := by
          constructor
          · positivity
          · rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hyθ.1 hbase.1)]
        calc
          θ ε y * Real.exp (-G y / ε) ≤ 1 * 1 :=
            mul_le_mul hyθ.2 hbase.2 hbase.1 (by norm_num)
          _ = 1 := by norm_num
      have hNident : N ε = ∫ y in K, θ ε y * Real.exp (-G y / ε) := by
        apply integral_congr_ae
        filter_upwards with y
        dsimp [N, θ, R]
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring
      have hdiffEq :
          (∫ y in K, θ ε y * Real.exp (-G y / ε)) - Z ε =
            ∫ y in K, (θ ε y - 1) * Real.exp (-G y / ε) := by
        rw [← integral_sub hprodInt hbaseInt]
        apply integral_congr_ae
        filter_upwards with y
        ring
      have hnormle :
          |(∫ y in K, (θ ε y - 1) * Real.exp (-G y / ε))| ≤
            ∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε) := by
        calc
          _ = ‖∫ y in K, (θ ε y - 1) * Real.exp (-G y / ε)‖ := by
            rw [Real.norm_eq_abs]
          _ ≤ ∫ y in K, ‖(θ ε y - 1) * Real.exp (-G y / ε)‖ :=
            norm_integral_le_integral_norm _
          _ = _ := by
            apply integral_congr_ae
            filter_upwards with y
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hratioeq : ratio ε - 1 =
          ((∫ y in K, θ ε y * Real.exp (-G y / ε)) - Z ε) / Z ε := by
        dsimp [ratio]
        rw [hNident]
        field_simp [ne_of_gt hZε]
      rw [hratioeq, hdiffEq]
      rw [abs_div, abs_of_pos hZε]
      exact (div_le_div_of_nonneg_right hnormle hZε.le)
    have hfirstTendsto : Tendsto (fun ε =>
        (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := squeeze_zero' hfirst hfirstle hsumabs
    have hratioAbs : Tendsto (fun ε => |ratio ε - 1|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        hsmall hfirstTendsto
    have hnorm : Tendsto (fun ε => ‖ratio ε - 1‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using hratioAbs
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hYeq : Y = K := hY
  have hratioY : (fun ε : ℝ =>
      (∫ y in Y, Real.exp (-(G y + omegaMod (G y)) / ε)) /
        transverseProfileIntegral G Y ε) = ratio := by
    funext ε
    have hnum :
        (∫ y in Y, Real.exp (-(G y + omegaMod (G y)) / ε)) = N ε := by
      dsimp [N]
      rw [hY]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
      have hy0 : 0 ≤ G y := hGnonneg y
      have hyr0 : G y ∈ Icc 0 r0 :=
        ⟨hy0, le_of_lt (lt_trans (by simpa [K] using hy) htilde0)⟩
      have heq := areaFormulaLowerOmegaExtension_eq omegaMod r0 (G y) hyr0
      change Real.exp (-(G y + omegaMod (G y)) / ε) =
        Real.exp (-(G y + omegaBar (G y)) / ε)
      rw [← heq]
    have hden : transverseProfileIntegral G Y ε = Z ε := by
      simp [transverseProfileIntegral, Z, K, hY]
    dsimp [ratio]
    rw [hnum, hden]
  rw [hratioY]
  exact hratio

private theorem areaFormulaLower_accessY_eq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (rtilde Hstar : ℝ) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : AccessGeometry U z P g G rtilde Hstar I Y N A B phi₀ scMinus scPlus) :
    Y = {y | G y < rtilde} := by
  rcases hAccess with ⟨_, _, _, _, _, _, _, _, _, _, _, hY, _⟩
  exact hY

set_option maxHeartbeats 400000 in
-- The finite graph partition, fiber count, and area-formula assembly exceed the default budget.
/-- The area formula lower step in the proof of Proposition (cg:prop:global-geometry): every
admissible cut carries the lower Gibbs area bound, and the corrected transverse mass has the same
asymptotic as its uncorrected profile integral. -/
theorem globalAreaFormulaLower {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ)
    (scMinus scPlus rstar Hstar : ℝ) (rtilde : ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hAccess : AccessGeometry U z P g G rtilde Hstar I Y N A B phi₀ scMinus scPlus)
    (hProfiles : ∃ r0, 0 < r0 ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r0} ∧ Bornology.IsBounded {y | G y < r0} ∧
      4 * rstar < r0 ∧ MonotoneOn omegaMod (Set.Icc 0 r0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar), 0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) ∧
      Tendsto (fun t => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hSplit : ∀ s y, s ∈ I → y ∈ Y →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε, 0 < ε → ε < ε₀ → ∀ S : Set (GKEK.Phase d), S ∈ GKEK.phaseCuts hd A B →
        ENNReal.ofReal (Real.exp (-Hstar / ε) *
          ∫ y in Y, Real.exp (-(G y + omegaMod (G y)) / ε)) ≤
        ∫⁻ y in P.symm '' S,
          ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂μHE[2 * d - 1]) ∧
      Tendsto
        (fun ε : ℝ => (∫ y in Y, Real.exp (-(G y + omegaMod (G y)) / ε)) /
          (GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  rcases hProfiles with
    ⟨r0, hr0, hgConv, hGConv, hgNonneg, hGNonneg, hgZero, hGZero,
      hgBound, hGBound, h4r, hωmono, hωbounds, hωlimit⟩
  let m : ℕ := 2 * d - 1
  let E := EuclideanSpace ℝ (Fin m)
  have hm : Module.finrank ℝ (GKEK.Phase d) = m + 1 := by
    simpa [m] using hd
  have hYeq := areaFormulaLower_accessY_eq U z P g G rtilde Hstar I Y N A B
    phi₀ scMinus scPlus hAccess
  have hrstar : 0 < rstar := by nlinarith [hScale.2]
  have hrtildeStar : rtilde < rstar := by nlinarith [hScale.2]
  have hrtilde0 : rtilde < r0 := by nlinarith [hScale.2, h4r]
  have hYsub : Y ⊆ {y : E | G y < r0} := by
    intro y hy
    rw [hYeq] at hy
    exact lt_trans hy hrtilde0
  have hYbounded : Bornology.IsBounded Y := hGBound.subset hYsub
  have hYcompact : IsCompact (closure Y) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hYbounded.closure
  have hProfiles' : ∃ r0, 0 < r0 ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r0} ∧ Bornology.IsBounded {y | G y < r0} ∧
      4 * rstar < r0 ∧ MonotoneOn omegaMod (Set.Icc 0 r0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar), 0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) ∧
      Tendsto (fun t => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    exact ⟨r0, hr0, hgConv, hGConv, hgNonneg, hGNonneg, hgZero, hGZero,
      hgBound, hGBound, h4r, hωmono, hωbounds, hωlimit⟩
  obtain ⟨tMinus, sMinus, sPlus, tPlus, htMinus, htPlus, htTop, hI,
      Ψ, Ψinv, O, V, hO, hV, hMaps, hMapsInv, hInvLeft, hInvRight,
      hΨCD, hΨinvCD, hChartTube, hBridge, hFaceA, hFaceB, hLowLeft, hLowRight,
      hCData⟩ :=
    GKEK.Internal.Diffusive.globalFiberProjection hd U hUlip z P Hstar rstar rtilde
      hScale I Y N A B g G omegaMod phi₀ scMinus scPlus hAccess hProfiles' hSplit
  rcases hCData with ⟨CΨ, εTube, hCΨ, hεTube, hFiberProjection⟩
  have hChartCompact : IsCompact
      (WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y)) := by
    exact (isCompact_Icc.prod hYcompact).image_of_continuousOn
      (WithLp.prod_continuous_toLp 2 ℝ E).continuousOn
  let tube : Set (GKEK.Phase d) :=
    Ψ '' (WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y))
  have hTubeCompact : IsCompact tube := by
    apply hChartCompact.image_of_continuousOn
    exact hΨCD.continuousOn.mono hChartTube
  have hTubeV : tube ⊆ V := by
    intro x hx
    rcases hx with ⟨c, hc, rfl⟩
    exact hMaps (hChartTube hc)
  have hVopen : IsOpen V := hV
  refine ⟨εTube, hεTube, ?_, ?_⟩
  · intro ε hε hεlt S hSmem
    rcases hSmem with ⟨hSurface, hdisj, hmeets⟩
    have hFiberData := hFiberProjection ε hε hεlt S ⟨hSurface, hdisj, hmeets⟩
    rcases hFiberData with ⟨hIncidence, hCompare⟩
    obtain ⟨n, Q, hgraph, r, y₀, W, hpatch, hcover⟩ :=
      areaFormulaLower_finiteGraphCover hm S V hSurface hVopen (S ∩ tube)
        (hTubeCompact.inter_left hSurface.1)
        (by intro x hx; exact hx.1)
        (by intro x hx; exact hTubeV hx.2)
    have hKmeas : MeasurableSet (S ∩ tube) :=
      (hTubeCompact.inter_left hSurface.1).isClosed.measurableSet
    obtain ⟨piece, hpieceInfo, hpieceDisj, hpieceUnion⟩ :=
      areaFormulaLower_disjointFiniteOpenCover n (S ∩ tube) W hKmeas
        (fun i => (hpatch i).2.2.1) hcover
    let φ : Fin n → E → GKEK.Phase d := fun i =>
      areaFormulaLowerGraphPhaseParam P (Q i) (hgraph i)
    let θ : Fin n → E → GKEK.Chart m := fun i =>
      areaFormulaLowerGraphParam P (Q i) (hgraph i)
    let ball : Fin n → Set E := fun i => Metric.ball (y₀ i) (r i)
    let paramPiece : Fin n → Set E := fun i => ball i ∩ (φ i) ⁻¹' piece i
    have hparamMeas : ∀ i, MeasurableSet (paramPiece i) := by
      intro i
      apply MeasurableSet.inter Metric.isOpen_ball.measurableSet
      exact (hpieceInfo i).1.preimage ((areaFormulaLowerGraphPhaseParam_contDiff
        P (Q i) (hgraph i) (hpatch i).2.1).continuous.measurable)
    have hφCD : ∀ i, ContDiff ℝ 1 (φ i) := by
      intro i
      exact areaFormulaLowerGraphPhaseParam_contDiff P (Q i) (hgraph i) (hpatch i).2.1
    have hθCD : ∀ i, ContDiff ℝ 1 (θ i) := by
      intro i
      exact areaFormulaLowerGraphParam_contDiff P (Q i) (hgraph i) (hpatch i).2.1
    have hθLeft : ∀ i u, areaFormulaLowerGraphLeft P (Q i) (θ i u) = u := by
      intro i u
      exact areaFormulaLowerGraphParam_left P (Q i) (hgraph i) u
    have hθInj : ∀ i, Function.Injective (θ i) := by
      intro i u v huv
      have := congrArg (areaFormulaLowerGraphLeft P (Q i)) huv
      simpa [hθLeft] using this
    have hθφ : ∀ i u, θ i u = P.symm (φ i u) := by
      intro i u
      simp [θ, φ, areaFormulaLowerGraphParam, areaFormulaLowerGraphPhaseParam]
    have hφInj : ∀ i, Function.Injective (φ i) := by
      intro i u v huv
      apply hθInj i
      rw [hθφ, hθφ, huv]
    have hφImage : ∀ i, φ i '' paramPiece i = piece i := by
      intro i
      apply subset_antisymm
      · rintro x ⟨u, ⟨huBall, huPiece⟩, rfl⟩
        exact Set.mem_preimage.mp huPiece
      · intro x hx
        have hxK : x ∈ S ∩ tube := (hpieceInfo i).2 hx |>.1
        have hxS : x ∈ S := hxK.1
        have hxW : x ∈ W i := (hpieceInfo i).2 hx |>.2
        rcases (hpatch i).2.2.2.1 x hxS hxW with ⟨u, hu, hxu⟩
        have hxu' : x = φ i u := by
          simpa [φ, areaFormulaLowerGraphPhaseParam, areaFormulaLowerGraphParam] using hxu
        refine ⟨u, ⟨hu, ?_⟩, hxu'.symm⟩
        change φ i u ∈ piece i
        rw [← hxu']
        exact hx
    have hθImage : ∀ i, θ i '' paramPiece i = P.symm '' piece i := by
      intro i
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨φ i u, Set.mem_preimage.mp hu.2, (hθφ i u).symm⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ φ i '' paramPiece i := by rw [hφImage i]; exact hx
        rcases hx' with ⟨u, hu, rfl⟩
        exact ⟨u, hu, hθφ i u⟩
    let omegaBar : ℝ → ℝ := areaFormulaLowerOmegaExtension omegaMod r0
    let Pi : GKEK.Phase d → E := fun x => (WithLp.ofLp (Ψinv x)).2
    let q : E → ℝ≥0∞ := fun y => ENNReal.ofReal
      (Real.exp (-(Hstar + G y + omegaBar (G y)) / ε))
    let w : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal
      (Real.exp (-GKEK.ham U x / ε))
    have hωbarMono : Monotone omegaBar :=
      areaFormulaLowerOmegaExtension_mono omegaMod r0 hr0 hωmono
    have hωbarMeas : Measurable omegaBar := hωbarMono.measurable
    have hGcont : Continuous G := continuousOn_univ.mp (hGConv.continuousOn isOpen_univ)
    have hqMeas : Measurable q := by
      apply ENNReal.measurable_ofReal.comp
      exact Real.continuous_exp.measurable.comp
        (((measurable_const.add hGcont.measurable).add
          (hωbarMeas.comp hGcont.measurable)).neg.div_const ε)
    have hcoordCD : ContDiff ℝ 1 (fun c : GKEK.Chart m => (WithLp.ofLp c).2) := by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
      have he : ContDiff ℝ 1 (e : GKEK.Chart m → ℝ × E) := ContinuousLinearEquiv.contDiff _
      exact (contDiff_snd : ContDiff ℝ 1 (fun p : ℝ × E => p.2)).comp he
    have hPiCD : ContDiffOn ℝ 1 Pi V := by
      change ContDiffOn ℝ 1 ((fun c : GKEK.Chart m => (WithLp.ofLp c).2) ∘ Ψinv) V
      exact hcoordCD.contDiffOn.comp hΨinvCD (fun _ _ => Set.mem_univ _)
    have hclosedMap : ∀ i u, u ∈ Metric.closedBall (y₀ i) (r i) → φ i u ∈ V := by
      intro i u hu
      simpa [φ, areaFormulaLowerGraphPhaseParam, areaFormulaLowerGraphParam] using
        ((hpatch i).2.2.2.2 u hu).1
    let fproj : Fin n → E → E := fun i u => Pi (φ i u)
    have hfprojCD : ∀ i, ContDiffOn ℝ 1 (fproj i)
        (Metric.closedBall (y₀ i) (r i)) := by
      intro i
      exact hPiCD.comp (hφCD i).contDiffOn (hclosedMap i)
    have hExtensions : ∀ i, ∃ Kπ : ℝ≥0, ∃ πext : E → E,
        LipschitzWith (lipschitzExtensionConstant E * Kπ) πext ∧
        EqOn (fproj i) πext (Metric.closedBall (y₀ i) (r i)) := by
      intro i
      obtain ⟨Kπ, hLip⟩ := (hfprojCD i).exists_lipschitzOnWith
        (by norm_num) (convex_closedBall _ _) (isCompact_closedBall _ _)
      exact ⟨Kπ, hLip.extend_finite_dimension⟩
    choose Kπ πext hπlip hπeq using hExtensions
    have hπeqOnPiece : ∀ i u, u ∈ paramPiece i → πext i u = Pi (φ i u) := by
      intro i u hu
      have hclosed : u ∈ Metric.closedBall (y₀ i) (r i) :=
        (Metric.ball_subset_closedBall hu.1)
      exact (hπeq i hclosed).symm
    have hφDiffImm : ∀ i u, DifferentiableAt ℝ (φ i) u ∧
        Function.Injective (fderiv ℝ (φ i) u) := by
      intro i u
      exact ⟨(hφCD i).contDiffAt.differentiableAt (by norm_num),
        areaFormulaLowerGraphPhaseParam_fderiv_injective P (Q i) (hgraph i)
          (hpatch i).2.1 u⟩
    have hθDiff : ∀ i u, DifferentiableAt ℝ (θ i) u := by
      intro i u
      exact (hθCD i).contDiffAt.differentiableAt (by norm_num)
    have hθImm : ∀ i u, Function.Injective (fderiv ℝ (θ i) u) := by
      intro i u
      exact areaFormulaLowerGraphParam_fderiv_injective P (Q i) (hgraph i)
        (hpatch i).2.1 u
    have hθDeriv : ∀ i u,
        fderiv ℝ (θ i) u =
          ((P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart m).comp
            (fderiv ℝ (φ i) u)) := by
      intro i u
      have hdiff : DifferentiableAt ℝ (φ i) u :=
        ((hφCD i).contDiffAt).differentiableAt (by norm_num)
      have hfun : θ i = (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart m) ∘ (φ i) := by
        funext x
        exact hθφ i x
      rw [hfun]
      exact ContinuousLinearMap.fderiv_comp_left (f := φ i)
        (g := (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart m)) hdiff
    have hChartwise : ∀ i,
        (∫⁻ y, ∑' u : {u : E //
          u ∈ paramPiece i ∩ (πext i) ⁻¹' {y}}, q (πext i u)
          ∂μHE[m]) ≤
          ∫⁻ x in θ i '' paramPiece i, w (P x) ∂μHE[m] := by
      intro i
      apply areaFormulaLower_chartwiseMultiplicity P (θ i) (paramPiece i)
        (hparamMeas i)
        (fun u hu => hθDiff i u)
        (fun u hu => hθImm i u)
        (hθInj i).injOn
        Pi (πext i) (lipschitzExtensionConstant E * Kπ i) (hπlip i)
        (fun u hu => (hπeqOnPiece i u hu).trans (by rfl)) q hqMeas w
      intro u hu
      have huBall : u ∈ ball i := hu.1
      have huClosed : u ∈ Metric.closedBall (y₀ i) (r i) := Metric.ball_subset_closedBall huBall
      have hpointFamily := hCompare (φ i) (ball i) Metric.isOpen_ball (hφCD i).contDiffOn
        (fun u hu v hv huv => (hφInj i) huv)
        (fun u hu => hφDiffImm i u)
        (by
          intro x hx
          rcases hx with ⟨u, hu, rfl⟩
          have huClosed : u ∈ Metric.closedBall (y₀ i) (r i) := Metric.ball_subset_closedBall hu
          simpa [φ, areaFormulaLowerGraphPhaseParam, areaFormulaLowerGraphParam] using
            ((hpatch i).2.2.2.2 u huClosed).2)
      have huTube : φ i u ∈ tube := ((hpieceInfo i).2 hu.2).1.2
      have huV : φ i u ∈ V := hTubeV huTube
      have hpoint := hpointFamily u huBall huV huTube
      have hcoordTube : Pi (φ i u) ∈ closure Y := by
        rcases huTube with ⟨c, hc, hxu⟩
        have hΨinv : Ψinv (φ i u) = c := by
          rw [← hxu]
          exact hInvLeft c (hChartTube hc)
        change (WithLp.ofLp (Ψinv (φ i u))).2 ∈ closure Y
        rw [hΨinv]
        rcases hc with ⟨p, hp, rfl⟩
        simpa using hp.2
      have hYclosureBound : closure Y ⊆ {y : E | G y ≤ rtilde} := by
        apply closure_minimal ?_ (isClosed_le hGcont continuous_const)
        rw [hYeq]
        intro y hy
        exact le_of_lt hy
      have hωEq : omegaBar (G (Pi (φ i u))) = omegaMod (G (Pi (φ i u))) := by
        exact areaFormulaLowerOmegaExtension_eq omegaMod r0 (G (Pi (φ i u)))
          ⟨hGNonneg _, le_trans (hYclosureBound hcoordTube) (le_of_lt hrtilde0)⟩
      have hPiAt : ContDiffAt ℝ 1 Pi (φ i u) := hPiCD.contDiffAt (hV.mem_nhds huV)
      have hprojAt : ContDiffAt ℝ 1 (fproj i) u := by
        change ContDiffAt ℝ 1 (Pi ∘ (φ i)) u
        exact ContDiffAt.comp u hPiAt (hφCD i).contDiffAt
      have hderivAt : DifferentiableAt ℝ (fproj i) u :=
        hprojAt.differentiableAt (by norm_num)
      have hderivExt : fderiv ℝ (πext i) u = fderiv ℝ (fproj i) u :=
        areaFormulaLower_fderiv_eq_of_eqOnClosedBall (fproj i) (πext i)
        (fun x hx => (hπeq i hx).symm) huBall
        hderivAt
      have hmetric := areaFormulaLowerChartMetric_sqrt P (fderiv ℝ (φ i) u)
      have hreal := hpoint.2.2.2.2
      rw [← hωEq] at hreal
      rw [hmetric, ← hθDeriv i u, ← hderivExt] at hreal
      change ENNReal.ofReal (fderiv ℝ (πext i) u).normDet *
          q (Pi (P (θ i u))) ≤
        ENNReal.ofReal (fderiv ℝ (θ i) u).normDet * w (P (θ i u))
      rw [hθφ i u, P.apply_symm_apply]
      simp only [q, w] at hreal ⊢
      rw [← ENNReal.ofReal_mul (LinearMap.normDet_nonneg _),
        ← ENNReal.ofReal_mul (LinearMap.normDet_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [hreal]
    let F : Fin n → E → ℝ≥0∞ := fun i y =>
      ∑' u : {u : E // u ∈ paramPiece i ∩ (πext i) ⁻¹' {y}}, q (πext i u)
    have hFiberPointwise : ∀ y ∈ Y, q y ≤ ∑ i : Fin n, F i y := by
      intro y hy
      rcases hIncidence y hy with ⟨t, ht, htS⟩
      let x : GKEK.Phase d := Ψ (WithLp.toLp 2 (t, y))
      have hc : WithLp.toLp 2 (t, y) ∈
          WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y) := by
        refine ⟨(t, y), ?_, rfl⟩
        exact ⟨⟨le_of_lt ht.1, le_of_lt ht.2⟩, subset_closure hy⟩
      have hxTube : x ∈ tube := ⟨_, hc, rfl⟩
      have hxK : x ∈ S ∩ tube := ⟨htS, hxTube⟩
      have hxPieceCover : x ∈ ⋃ i, piece i := by rw [← hpieceUnion]; exact hxK
      rcases mem_iUnion.mp hxPieceCover with ⟨i, hxPiece⟩
      have hxImage : x ∈ φ i '' paramPiece i := by
        rw [hφImage i]
        exact hxPiece
      rcases hxImage with ⟨u, hu, hxu⟩
      have hcO := hChartTube hc
      have hPiX : Pi x = y := by
        change (WithLp.ofLp (Ψinv x)).2 = y
        change (WithLp.ofLp (Ψinv (Ψ (WithLp.toLp 2 (t, y))))).2 = y
        rw [hInvLeft _ hcO]
      have hExtY : πext i u = y := by
        calc
          πext i u = Pi (φ i u) := hπeqOnPiece i u hu
          _ = Pi x := by rw [hxu]
          _ = y := hPiX
      have huFiber : u ∈ paramPiece i ∩ (πext i) ⁻¹' {y} := by
        refine ⟨hu, ?_⟩
        change πext i u = y
        exact hExtY
      have hqFiber : q y ≤ F i y := by
        calc
          q y = q (πext i u) := congrArg q hExtY.symm
          _ ≤ F i y := by
            exact le_tsum (fun v : {u : E // u ∈ paramPiece i ∩ (πext i) ⁻¹' {y}} =>
              q (πext i v)) (⟨u, huFiber⟩ :
              {u : E // u ∈ paramPiece i ∩ (πext i) ⁻¹' {y}})
      exact hqFiber.trans (Finset.single_le_sum
        (s := Finset.univ) (f := fun j : Fin n => F j y)
        (fun j hj => bot_le) (Finset.mem_univ i))
    have hYmeas : MeasurableSet Y := by
      rw [hYeq]
      exact (isOpen_lt hGcont continuous_const).measurableSet
    have hFiberMeas : ∀ i, AEMeasurable (F i) (μHE[m]) := by
      intro i
      have h := (hπlip i).aemeasurable_tsum_fiber
        (hparamMeas i).nullMeasurableSet
        (hqMeas.comp (hπlip i).continuous.measurable)
      simpa [F, E, finrank_euclideanSpace_fin] using h
    have hSumFiber :
        (∫⁻ y, ∑ i : Fin n, F i y ∂μHE[m]) =
          ∑ i : Fin n, ∫⁻ y, F i y ∂μHE[m] := by
      simpa using (lintegral_finsetSum' (μ := μHE[m]) (s := Finset.univ)
        (f := F) (fun i hi => hFiberMeas i))
    have hFiberIntegral :
        (∫⁻ y in Y, q y ∂μHE[m]) ≤
          ∫⁻ y, ∑ i : Fin n, F i y ∂μHE[m] := by
      calc
        _ ≤ ∫⁻ y in Y, ∑ i : Fin n, F i y ∂μHE[m] := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hYmeas] with y hy
          exact hFiberPointwise y hy
        _ ≤ ∫⁻ y, ∑ i : Fin n, F i y ∂μHE[m] := by
          simpa [E, m] using
            (lintegral_mono_set (μ := μHE[m]) (s := Y) (t := Set.univ)
              (f := fun y : E => ∑ i : Fin n, F i y) (subset_univ Y))
    have hImageMeas : ∀ i, MeasurableSet (θ i '' paramPiece i) := by
      intro i
      rw [hθImage i]
      have hImagePre : P.symm '' piece i = P ⁻¹' piece i := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨P x, hx, by simp⟩
      rw [hImagePre]
      exact (hpieceInfo i).1.preimage P.continuous.measurable
    have hImageDisjoint : ∀ i j, i ≠ j →
        Disjoint (θ i '' paramPiece i) (θ j '' paramPiece j) := by
      intro i j hij
      rw [hθImage i, hθImage j]
      apply Set.disjoint_left.mpr
      intro x hx₁ hx₂
      rcases hx₁ with ⟨a, ha, rfl⟩
      rcases hx₂ with ⟨b, hb, hab⟩
      have hab' : a = b := P.symm.injective hab.symm
      subst b
      exact (Set.disjoint_left.mp (hpieceDisj i j hij) ha) hb
    have hImageUnion :
        (⋃ i : Fin n, θ i '' paramPiece i) = P.symm '' (S ∩ tube) := by
      calc
        (⋃ i : Fin n, θ i '' paramPiece i) = ⋃ i : Fin n, P.symm '' piece i := by
          apply iUnion_congr
          intro i
          exact hθImage i
        _ = P.symm '' (⋃ i : Fin n, piece i) := by
          simp only [Set.image_iUnion]
        _ = P.symm '' (S ∩ tube) := congrArg (fun K => P.symm '' K) hpieceUnion.symm
    have hSumSurface :
        (∑ i : Fin n, ∫⁻ x in θ i '' paramPiece i, w (P x) ∂μHE[m]) =
          ∫⁻ x in P.symm '' (S ∩ tube), w (P x) ∂μHE[m] := by
      have hBiUnion := lintegral_biUnion_finset
        (μ := μHE[m])
        (s := (Finset.univ : Finset (Fin n)))
        (t := fun i => θ i '' paramPiece i)
        (f := fun x : GKEK.Chart m => w (P x))
        (fun i hi j hj hij => hImageDisjoint i j hij)
        (fun i hi => hImageMeas i)
      have hBiUnion' :
          (∫⁻ x in ⋃ i : Fin n, θ i '' paramPiece i, w (P x) ∂μHE[m]) =
            ∑ i : Fin n, ∫⁻ x in θ i '' paramPiece i, w (P x) ∂μHE[m] := by
        simpa using hBiUnion
      rw [← hImageUnion]
      exact hBiUnion'.symm
    have hImageSub : P.symm '' (S ∩ tube) ⊆ P.symm '' S :=
      Set.image_mono (inter_subset_left)
    have hμ : (μHE[m] : Measure E) = volume := by
      simpa [E, finrank_euclideanSpace_fin] using
        (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
    have hFiberIntegralMixed :
        (∫⁻ y in Y, q y ∂volume) ≤
          ∫⁻ y, ∑ i : Fin n, F i y ∂μHE[m] := by
      calc
        _ = ∫⁻ y in Y, q y ∂μHE[m] := by rw [hμ]
        _ ≤ ∫⁻ y, ∑ i : Fin n, F i y ∂μHE[m] := hFiberIntegral
    have hAreaAssembled :
        (∫⁻ y in Y, q y ∂volume) ≤
          ∫⁻ x in P.symm '' S, w (P x) ∂μHE[m] := by
      calc
        _ ≤ ∫⁻ y, ∑ i : Fin n, F i y ∂μHE[m] := hFiberIntegralMixed
        _ = ∑ i : Fin n, ∫⁻ y, F i y ∂μHE[m] := hSumFiber
        _ ≤ ∑ i : Fin n,
            ∫⁻ x in θ i '' paramPiece i, w (P x) ∂μHE[m] := by
          apply Finset.sum_le_sum
          intro i hi
          exact hChartwise i
        _ = ∫⁻ x in P.symm '' (S ∩ tube), w (P x) ∂μHE[m] := hSumSurface
        _ ≤ ∫⁻ x in P.symm '' S, w (P x) ∂μHE[m] := lintegral_mono_set hImageSub
    have hωzero : omegaMod 0 = 0 := by
      have h := hωbounds 0 ⟨le_rfl, by linarith [hr0]⟩
      linarith
    have hωbarZero : omegaBar 0 = 0 := by
      dsimp [omegaBar]
      rw [areaFormulaLowerOmegaExtension_eq omegaMod r0 0 ⟨le_rfl, hr0.le⟩, hωzero]
    have hωbarNonneg : ∀ y ∈ Y, 0 ≤ omegaBar (G y) := by
      intro y hy
      rw [← hωbarZero]
      exact hωbarMono (hGNonneg y)
    have hωEqY : ∀ y ∈ Y, omegaBar (G y) = omegaMod (G y) := by
      intro y hy
      apply areaFormulaLowerOmegaExtension_eq omegaMod r0 (G y)
      rw [hYeq] at hy
      exact ⟨hGNonneg y, le_of_lt (lt_trans hy hrtilde0)⟩
    let fbar : E → ℝ := fun y => Real.exp (-(G y + omegaBar (G y)) / ε)
    let ftarget : E → ℝ := fun y => Real.exp (-(G y + omegaMod (G y)) / ε)
    let Aconst : ℝ := Real.exp (-Hstar / ε)
    have hfbarMeas : Measurable fbar := by
      apply Real.continuous_exp.measurable.comp
      exact (((hGcont.measurable.add (hωbarMeas.comp hGcont.measurable)).neg.div_const ε))
    have hfbarBound : ∀ y ∈ Y, ‖fbar y‖ ≤ 1 := by
      intro y hy
      have hexp : 0 < fbar y := Real.exp_pos _
      have hsum : 0 ≤ G y + omegaBar (G y) :=
        add_nonneg (hGNonneg y) (hωbarNonneg y hy)
      rw [Real.norm_eq_abs, abs_of_pos hexp, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    have hYfinite : volume Y < ⊤ := hYbounded.measure_lt_top
    have hfbarInt : IntegrableOn fbar Y volume := by
      apply IntegrableOn.of_bound hYfinite.lt_top hfbarMeas.aestronglyMeasurable 1
      filter_upwards [ae_restrict_mem hYmeas] with y hy
      exact hfbarBound y hy
    have hftargetEq : ∀ y ∈ Y, ftarget y = fbar y := by
      intro y hy
      simp only [ftarget, fbar]
      rw [hωEqY y hy]
    have hftargetInt : IntegrableOn ftarget Y volume :=
      hfbarInt.congr_fun (fun y hy => (hftargetEq y hy).symm) hYmeas
    have hScaledInt : IntegrableOn (fun y : E => Aconst * ftarget y) Y volume :=
      hftargetInt.const_mul Aconst
    have hScaledNonneg : 0 ≤ᵐ[volume.restrict Y] fun y : E => Aconst * ftarget y := by
      filter_upwards [ae_restrict_mem hYmeas] with y hy
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    have hTargetToLintegral :
        ENNReal.ofReal (Aconst * (∫ y in Y, ftarget y)) =
          ∫⁻ y in Y, q y ∂volume := by
      rw [← integral_const_mul]
      rw [ofReal_integral_eq_lintegral_ofReal hScaledInt hScaledNonneg]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hYmeas] with y hy
      have hExp : Aconst * ftarget y =
          Real.exp (-(Hstar + G y + omegaBar (G y)) / ε) := by
        rw [← Real.exp_add]
        congr 1
        rw [hωEqY y hy]
        ring
      simp only [q]
      rw [hExp]
    have hTargetIntegralEq :
        (∫ y in Y, ftarget y) =
          ∫ y in Y, Real.exp (-(G y + omegaMod (G y)) / ε) := by
      rfl
    calc
      ENNReal.ofReal (Real.exp (-Hstar / ε) *
          ∫ y in Y, Real.exp (-(G y + omegaMod (G y)) / ε)) =
          ∫⁻ y in Y, q y ∂volume := by
        simpa [Aconst, hTargetIntegralEq] using hTargetToLintegral
      _ ≤ ∫⁻ x in P.symm '' S, w (P x) ∂μHE[m] := hAreaAssembled
  · exact areaFormulaLower_transverseLimit G omegaMod Y r0 rstar rtilde
      hr0 hrstar h4r hScale.1 hrtildeStar hGConv hGNonneg hGZero hGBound
      hωmono hωbounds hωlimit hYeq

end GKEK.Internal.Diffusive

end
