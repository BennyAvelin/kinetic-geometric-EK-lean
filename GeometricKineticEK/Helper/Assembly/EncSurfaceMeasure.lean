/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Std.StdAreaFormula
public import GeometricKineticEK.Frozen.Defs.IsC1Hypersurface

/-!
# Surface measure identities for C¹ hypersurfaces
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

/-- The identification of the Hausdorff surface measure with the surface measure on C¹ cuts:
Euclidean Hausdorff measure on configuration cuts and its chart-metric pushforward on phase cuts
have the stated C¹ area densities. -/
private theorem chartMetricGram_sqrt {d m : ℕ} (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (ψ : EuclideanSpace ℝ (Fin m) → GKEK.Chart m) (y : EuclideanSpace ℝ (Fin m)) :
    Real.sqrt (Matrix.det (fun i j : Fin m =>
      GKEK.Internal.Assembly.ekChartMetric P
        (P (fderiv ℝ ψ y (EuclideanSpace.single i 1)))
        (P (fderiv ℝ ψ y (EuclideanSpace.single j 1))))) =
      (fderiv ℝ ψ y).normDet := by
  let D := fderiv ℝ ψ y
  have hdet := LinearMap.normDet_sq_eq_det_gram D.toLinearMap
    (EuclideanSpace.basisFun (Fin m) ℝ)
  have hdet' : D.normDet ^ 2 =
      (Matrix.gram ℝ (fun i : Fin m => D ((EuclideanSpace.basisFun (Fin m) ℝ) i))).det := by
    simpa using hdet
  have hmatrix : Matrix.det (fun i j : Fin m =>
      GKEK.Internal.Assembly.ekChartMetric P
        (P (D (EuclideanSpace.single i 1)))
        (P (D (EuclideanSpace.single j 1)))) =
      (Matrix.gram ℝ (fun i : Fin m => D ((EuclideanSpace.basisFun (Fin m) ℝ) i))).det := by
    congr 1
    ext i j
    simp [GKEK.Internal.Assembly.ekChartMetric, Matrix.gram_apply,
      EuclideanSpace.basisFun_apply]
  rw [hmatrix, ← hdet']
  simp [D, Real.sqrt_sq_eq_abs, abs_of_nonneg (LinearMap.normDet_nonneg _)]

private theorem restrict_self {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    (μ.restrict s).restrict s = μ.restrict s :=
  Measure.restrict_restrict_of_subset (Subset.rfl)

private theorem lintegral_map_restrict_image {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} (hf : MeasurableEmbedding f) (μ : Measure α)
    (s : Set α) (g : β → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y in f '' s, g y ∂Measure.map f (μ.restrict s)) =
      ∫⁻ x in s, g (f x) ∂μ := by
  have hself :
      (Measure.map f (μ.restrict s)).restrict (f '' s) = Measure.map f (μ.restrict s) := by
    rw [hf.restrict_map, hf.injective.preimage_image, restrict_self]
  change ∫⁻ y, g y ∂(Measure.map f (μ.restrict s)).restrict (f '' s) = _
  rw [hself]
  exact MeasureTheory.lintegral_map hg hf.measurable

/-- The identification of the Hausdorff surface measure with the surface measure on C¹ cuts: the
configuration and phase chart formulas for Euclidean Hausdorff measure and its chart-metric density.
-/
theorem surfaceMeasure {d : ℕ} : (∀ {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hm :
    Module.finrank ℝ E = m + 1) (S : Set E) (_hS : GKEK.IsC1Hypersurface S hm) (φ :
    EuclideanSpace ℝ (Fin m) → E) (V : Set (EuclideanSpace ℝ (Fin m))) (_hV : IsOpen V) (_hφ :
    ContDiffOn ℝ 1 φ V) (_hφdiff : ∀ y ∈ V, DifferentiableAt ℝ φ y) (_hφimm : ∀ y ∈ V,
    Function.Injective (fderiv ℝ φ y)) (_hbij : Set.InjOn φ V) (_hφS : φ '' V ⊆ S) (T : Set
    (EuclideanSpace ℝ (Fin m))) (_hT : MeasurableSet T) (_hTV : T ⊆ V) (f : E → ℝ≥0∞) (_hf :
    Measurable f), Measure.map (T.domRestrict φ) ((volume.withDensity fun y => ENNReal.ofReal
    (fderiv ℝ φ y).normDet).comap (↑)) = μHE[m].restrict (φ '' T) ∧ (∫⁻ x in φ '' T, f x ∂μHE[m]
    = ∫⁻ y in T, f (φ y) * ENNReal.ofReal (fderiv ℝ φ y).normDet ∂volume) ∧ (m = 0 → ∫⁻ x in φ
    '' T, f x ∂μHE[0] = ∫⁻ y in T, f (φ y) ∂volume)) ∧ (∀ mPhase : ℕ, ∀ hPhase : Module.finrank
    ℝ (GKEK.Phase d) = mPhase + 1, ∀ Sphase : Set (GKEK.Phase d), GKEK.IsC1Hypersurface Sphase
    hPhase → ∀ P : GKEK.Chart mPhase ≃L[ℝ] GKEK.Phase d, Measure.map P (μHE[mPhase].restrict
    (P.symm '' Sphase)) = (Measure.map P (μHE[mPhase])).restrict Sphase ∧ (∀ F : GKEK.Phase d →
    ℝ≥0∞, Measurable F → (∫⁻ x in Sphase, F x ∂((Measure.map P (μHE[mPhase])).restrict Sphase) =
    ∫⁻ y in P.symm '' Sphase, F (P y) ∂μHE[mPhase])) ∧ (∀ ψ : EuclideanSpace ℝ (Fin mPhase) →
    GKEK.Chart mPhase, ∀ W : Set (EuclideanSpace ℝ (Fin mPhase)), IsOpen W → (_hψ : ContDiffOn ℝ
    1 ψ W) → (∀ y ∈ W, DifferentiableAt ℝ ψ y) → (∀ y ∈ W, Function.Injective (fderiv ℝ ψ y)) →
    Set.InjOn ψ W → ψ '' W ⊆ P.symm '' Sphase → ∀ T' : Set (EuclideanSpace ℝ (Fin mPhase)),
    MeasurableSet T' → T' ⊆ W → Measure.map (fun y => P (ψ y)) ((volume.withDensity fun y =>
    ENNReal.ofReal (fderiv ℝ ψ y).normDet).restrict T') = Measure.map P (μHE[mPhase].restrict
    (P.symm '' (P '' (ψ '' T')))) ∧ ∀ F : GKEK.Phase d → ℝ≥0∞, Measurable F → (∫⁻ x in P '' (ψ
    '' T'), F x ∂(Measure.map P (μHE[mPhase].restrict (P.symm '' (P '' (ψ '' T'))))) = ∫⁻ y in
    T', F (P (ψ y)) * ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin mPhase =>
    GKEK.Internal.Assembly.ekChartMetric P (P (fderiv ℝ ψ y (EuclideanSpace.single i 1))) (P
    (fderiv ℝ ψ y (EuclideanSpace.single j 1)))))) ∂volume) ∧ (mPhase = 0 → ∫⁻ x in P '' (ψ ''
    T'), F x ∂(Measure.map P (μHE[0].restrict (P.symm '' (P '' (ψ '' T'))))) = ∫⁻ y in T', F (P
    (ψ y)) ∂volume))) := by
  constructor
  · intro m E instNorm instInner instFinite instMeas instBorel hm S hS φ V hV hφ hφdiff hφimm
      hbij hφS T hT hTV f hf
    refine ⟨?_, ?_, ?_⟩
    · simpa only [finrank_euclideanSpace_fin] using
        (GKEK.Internal.Std.areaFormulaChartMeasure hT
          (fun y hy => hφdiff y (hTV hy))
          (fun y hy => hφimm y (hTV hy)) (hbij.mono hTV))
    · simpa only [finrank_euclideanSpace_fin, mul_comm] using
        (TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hT
          (fun y hy => hφdiff y (hTV hy))
          (fun y hy => hφimm y (hTV hy)) (hbij.mono hTV) f)
    · intro hm0
      subst m
      simpa [LinearMap.normDet_of_subsingleton] using
        (TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hT
          (fun y hy => hφdiff y (hTV hy))
          (fun y hy => hφimm y (hTV hy)) (hbij.mono hTV) f)
  · intro mPhase hPhase Sphase hSphase P
    have hPmeas : Measurable P := P.continuous.measurable
    have hPembed : MeasurableEmbedding P := P.toHomeomorph.measurableEmbedding
    have hpre : P ⁻¹' Sphase = P.symm '' Sphase := by
      ext x
      constructor
      · intro hx
        exact ⟨P x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    have hphaseMap :
        Measure.map P (μHE[mPhase].restrict (P.symm '' Sphase)) =
          (Measure.map P (μHE[mPhase])).restrict Sphase := by
      simpa [hpre] using
        (Measure.restrict_map hPmeas hSphase.1.measurableSet).symm
    refine ⟨hphaseMap, ?_, ?_⟩
    · intro F hF
      rw [restrict_self]
      rw [← hphaseMap]
      exact MeasureTheory.lintegral_map hF hPmeas
    · intro ψ W hW hψ hψdiff hψimm hbij hψS T' hT' hT'W
      let ν : Measure (EuclideanSpace ℝ (Fin mPhase)) :=
        volume.withDensity (fun y => ENNReal.ofReal (fderiv ℝ ψ y).normDet)
      have hψdiffT : ∀ y ∈ T', DifferentiableAt ℝ ψ y :=
        fun y hy => hψdiff y (hT'W hy)
      have hψimmT : ∀ y ∈ T', Function.Injective (fderiv ℝ ψ y) :=
        fun y hy => hψimm y (hT'W hy)
      have hψArea :
          Measure.map (T'.domRestrict ψ) (Measure.comap Subtype.val ν) =
            μHE[mPhase].restrict (ψ '' T') := by
        simpa only [finrank_euclideanSpace_fin] using
          (GKEK.Internal.Std.areaFormulaChartMeasure hT' hψdiffT hψimmT (hbij.mono hT'W))
      have hbaseMap :
          Measure.map (Subtype.val : T' → EuclideanSpace ℝ (Fin mPhase))
              (Measure.comap Subtype.val ν) = ν.restrict T' :=
        map_comap_subtype_coe hT' ν
      have hψcontinuous : Continuous (T'.domRestrict ψ) :=
        (continuousOn_iff_continuous_domRestrict).mp (hψ.continuousOn.mono hT'W)
      have hψmeas : Measurable (T'.domRestrict ψ) := hψcontinuous.measurable
      have hPψcontinuous : ContinuousOn (fun y => P (ψ y)) T' :=
        P.continuous.comp_continuousOn (hψ.continuousOn.mono hT'W)
      have hPψae : AEMeasurable (fun y => P (ψ y)) (ν.restrict T') :=
        hPψcontinuous.aemeasurable hT'
      have hPψae' :
          AEMeasurable (fun y => P (ψ y))
            (Measure.map (Subtype.val : T' → EuclideanSpace ℝ (Fin mPhase))
              (Measure.comap Subtype.val ν)) := by
        rw [hbaseMap]
        exact hPψae
      have hlocalMap :
          Measure.map (fun y => P (ψ y)) (ν.restrict T') =
            Measure.map P (μHE[mPhase].restrict (ψ '' T')) := by
        calc
          Measure.map (fun y => P (ψ y)) (ν.restrict T') =
              Measure.map (fun y => P (ψ y))
                (Measure.map (Subtype.val : T' → EuclideanSpace ℝ (Fin mPhase))
                  (Measure.comap Subtype.val ν)) := by rw [hbaseMap]
          _ = Measure.map (fun y : T' => P (ψ y)) (Measure.comap Subtype.val ν) := by
            simpa only [Function.comp_def] using
              (AEMeasurable.map_map_of_aemeasurable hPψae'
                (measurable_subtype_coe.aemeasurable :
                  AEMeasurable (Subtype.val : T' → EuclideanSpace ℝ (Fin mPhase))
                    (Measure.comap Subtype.val ν)))
          _ = Measure.map P
                (Measure.map (T'.domRestrict ψ) (Measure.comap Subtype.val ν)) := by
            rw [Measure.map_map hPmeas hψmeas]
            rfl
          _ = Measure.map P (μHE[mPhase].restrict (ψ '' T')) := by rw [hψArea]
      have himage : P.symm '' (P '' (ψ '' T')) = ψ '' T' := by
        ext z
        constructor
        · rintro ⟨v, ⟨u, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          exact ⟨y, hy, by simp⟩
        · rintro ⟨y, hy, rfl⟩
          refine ⟨P (ψ y), ⟨ψ y, ⟨y, hy, rfl⟩, rfl⟩, by simp⟩
      have hlocalMap' :
          Measure.map (fun y => P (ψ y)) (ν.restrict T') =
            Measure.map P
              (μHE[mPhase].restrict (P.symm '' (P '' (ψ '' T')))) := by
        simpa only [himage] using hlocalMap
      refine ⟨hlocalMap', ?_⟩
      intro F hF
      refine ⟨?_, ?_⟩
      · have hlin :
            (∫⁻ x in P '' (ψ '' T'), F x ∂
                Measure.map P (μHE[mPhase].restrict (ψ '' T'))) =
              ∫⁻ x in ψ '' T', F (P x) ∂μHE[mPhase] := by
          exact lintegral_map_restrict_image hPembed (μHE[mPhase]) (ψ '' T') F hF
        have harea :
            (∫⁻ x in ψ '' T', F (P x) ∂μHE[mPhase]) =
              ∫⁻ y in T', ENNReal.ofReal (fderiv ℝ ψ y).normDet * F (P (ψ y)) ∂volume := by
          simpa only [finrank_euclideanSpace_fin] using
            (TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hT'
              hψdiffT hψimmT (hbij.mono hT'W) (fun x => F (P x)))
        calc
          ∫⁻ x in P '' (ψ '' T'), F x ∂
              Measure.map P
                (μHE[mPhase].restrict (P.symm '' (P '' (ψ '' T')))) =
              ∫⁻ x in P '' (ψ '' T'), F x ∂
                Measure.map P (μHE[mPhase].restrict (ψ '' T')) := by rw [himage]
          _ = ∫⁻ x in ψ '' T', F (P x) ∂μHE[mPhase] := hlin
          _ = ∫⁻ y in T', F (P (ψ y)) *
              ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin mPhase =>
                GKEK.Internal.Assembly.ekChartMetric P
                  (P (fderiv ℝ ψ y (EuclideanSpace.single i 1)))
                  (P (fderiv ℝ ψ y (EuclideanSpace.single j 1)))))) ∂volume := by
            rw [harea]
            apply lintegral_congr_ae
            filter_upwards with y
            rw [chartMetricGram_sqrt]
            ring
      · intro hm0
        subst mPhase
        rw [himage]
        have hlin :
            (∫⁻ x in P '' (ψ '' T'), F x ∂
                Measure.map P (μHE[0].restrict (ψ '' T'))) =
              ∫⁻ x in ψ '' T', F (P x) ∂μHE[0] :=
          lintegral_map_restrict_image hPembed (μHE[0]) (ψ '' T') F hF
        have harea :
            (∫⁻ x in ψ '' T', F (P x) ∂μHE[0]) =
              ∫⁻ y in T', ENNReal.ofReal (fderiv ℝ ψ y).normDet * F (P (ψ y)) ∂volume := by
          simpa only [finrank_euclideanSpace_fin] using
            (TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hT'
              hψdiffT hψimmT (hbij.mono hT'W) (fun x => F (P x)))
        calc
          ∫⁻ x in P '' (ψ '' T'), F x ∂
              Measure.map P (μHE[0].restrict (ψ '' T')) =
              ∫⁻ x in ψ '' T', F (P x) ∂μHE[0] := hlin
          _ = ∫⁻ y in T', F (P (ψ y)) ∂volume := by
            rw [harea]
            apply lintegral_congr_ae
            filter_upwards with y
            simp [LinearMap.normDet_of_subsingleton]

end GKEK.Internal.Assembly

end
