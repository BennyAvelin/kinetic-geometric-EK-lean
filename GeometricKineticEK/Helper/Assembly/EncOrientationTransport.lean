/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal

/-!
# Orientation transport for diffusive saddles
-/

@[expose] public section

namespace GKEK.Internal.Assembly

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The reduction of an orientation-free diffusive chart to an oriented one: in every positive
transverse dimension, the prescribed first-coordinate reflection is an isometry with determinant
`-1`. -/
theorem orientationTransportReflection {d : ℕ} (hd0 : 0 < d) :
    ∃ F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)),
      LinearMap.det F.toLinearEquiv.toLinearMap = -1 ∧
        ∀ y, F y = y -
          ((2 : ℝ) * inner ℝ y
            (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))) •
            EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  classical
  have hm : 0 < 2 * d - 1 := by omega
  let i : Fin (2 * d - 1) := ⟨0, hm⟩
  let e : EuclideanSpace ℝ (Fin (2 * d - 1)) := EuclideanSpace.single i 1
  let F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)) := (ℝ ∙ e)ᗮ.reflection
  have he : e ≠ 0 := by
    intro hz
    have hcoord : e i = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin (2 * d - 1)) => x i) hz
    simp [e] at hcoord
  have hdet : LinearMap.det F.toLinearEquiv.toLinearMap = -1 := by
    change LinearMap.det ((ℝ ∙ e)ᗮ.reflection.toLinearEquiv).toLinearMap = -1
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal]
    rw [finrank_span_singleton he]
    norm_num
  have hnorm : ‖e‖ = 1 := by
    simp [e]
  have hformula (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      F y = y - (2 * inner ℝ y e) • e := by
    change (ℝ ∙ e)ᗮ.reflection y = y - (2 * inner ℝ y e) • e
    rw [Submodule.reflection_orthogonal]
    change - ((ℝ ∙ e).reflection y) = _
    rw [Submodule.reflection_singleton_apply]
    rw [hnorm, real_inner_comm e y]
    module
  refine ⟨F, hdet, ?_⟩
  intro y
  simpa [i, e] using hformula y

/-- The reduction of an orientation-free diffusive chart to an oriented one: composing the
transverse chart coordinate with an isometry and pulling back the transverse bridge set leaves the
physical bridge image unchanged. -/
theorem orientationTransportBridgeImage {d : ℕ} (z : GKEK.Phase d)
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)))
    (P P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I I' : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hP' : ∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y)))
    (hI' : I' = (I.1, F.symm '' I.2)) :
    (fun c => z + P' c) '' GKEK.Internal.Assembly.chartPairSet (I'.1 ×ˢ I'.2) =
      (fun c => z + P c) '' GKEK.Internal.Assembly.chartPairSet (I.1 ×ˢ I.2) := by
  subst I'
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    change c ∈ (WithLp.toLp 2) '' (I.1 ×ˢ (F.symm '' I.2)) at hc
    rcases hc with ⟨v, hv, rfl⟩
    rcases v with ⟨s, y⟩
    have hv' : s ∈ I.1 ∧ y ∈ F.symm '' I.2 := by simpa using hv
    rcases hv' with ⟨hs, ⟨y', hy', rfl⟩⟩
    refine ⟨WithLp.toLp 2 (s, y'), ?_, ?_⟩
    · change WithLp.toLp 2 (s, y') ∈ (WithLp.toLp 2) '' (I.1 ×ˢ I.2)
      exact ⟨(s, y'), ⟨hs, hy'⟩, rfl⟩
    · apply congrArg (fun q : GKEK.Phase d => z + q)
      simpa using (hP' s (F.symm y')).symm
  · rintro ⟨c, hc, rfl⟩
    change c ∈ (WithLp.toLp 2) '' (I.1 ×ˢ I.2) at hc
    rcases hc with ⟨v, hv, rfl⟩
    rcases v with ⟨s, y⟩
    have hv' : s ∈ I.1 ∧ y ∈ I.2 := by simpa using hv
    rcases hv' with ⟨hs, hy⟩
    refine ⟨WithLp.toLp 2 (s, F.symm y), ?_, ?_⟩
    · change WithLp.toLp 2 (s, F.symm y) ∈
        (WithLp.toLp 2) '' (I.1 ×ˢ (F.symm '' I.2))
      exact ⟨(s, F.symm y), ⟨hs, ⟨y, hy, rfl⟩⟩, rfl⟩
    · apply congrArg (fun q : GKEK.Phase d => z + q)
      simpa using hP' s (F.symm y)

/-- The reduction of an orientation-free diffusive chart to an oriented one: the pulled-back
transverse isometry does not change the physical chart metric. -/
theorem orientationTransportChartMetric {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)))
    (P P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hP' : ∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y))) :
    ∀ x y, GKEK.Internal.Assembly.ekChartMetric P' x y =
      GKEK.Internal.Assembly.ekChartMetric P x y := by
  intro x y
  let cx := P.symm x
  let cy := P.symm y
  let sx := (WithLp.ofLp cx).1
  let yx := (WithLp.ofLp cx).2
  let sy := (WithLp.ofLp cy).1
  let yy := (WithLp.ofLp cy).2
  have hcx : cx = WithLp.toLp 2 (sx, yx) := by
    apply (WithLp.ext_iff (p := 2)).2
    exact Prod.ext rfl rfl
  have hcy : cy = WithLp.toLp 2 (sy, yy) := by
    apply (WithLp.ext_iff (p := 2)).2
    exact Prod.ext rfl rfl
  have hinvX : P'.symm x = WithLp.toLp 2 (sx, F.symm yx) := by
    apply P'.injective
    rw [P'.apply_symm_apply, hP' sx (F.symm yx), F.apply_symm_apply]
    rw [← hcx]
    exact (P.apply_symm_apply x).symm
  have hinvY : P'.symm y = WithLp.toLp 2 (sy, F.symm yy) := by
    apply P'.injective
    rw [P'.apply_symm_apply, hP' sy (F.symm yy), F.apply_symm_apply]
    rw [← hcy]
    exact (P.apply_symm_apply y).symm
  rw [GKEK.Internal.Assembly.ekChartMetric, hinvX, hinvY,
    GKEK.Internal.Assembly.ekChartMetric]
  have hprod : inner ℝ (WithLp.toLp 2 (sx, F.symm yx))
      (WithLp.toLp 2 (sy, F.symm yy)) =
      inner ℝ (WithLp.toLp 2 (sx, yx)) (WithLp.toLp 2 (sy, yy)) := by
    simp [WithLp.prod_inner_apply, F.symm.inner_map_map]
  rw [hprod, ← hcx, ← hcy]

/-- The reduction of an orientation-free diffusive chart to an oriented one: set integrals are
preserved when the domain is pulled back by a transverse linear isometry. -/
theorem orientationTransportSetIntegral {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (Y : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ (y : EuclideanSpace ℝ (Fin m)) in F.symm '' Y, f (F y)
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))) =
      ∫ (y : EuclideanSpace ℝ (Fin m)) in Y, f y
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))) := by
  have hpre : F ⁻¹' Y = F.symm '' Y := by
    ext y
    constructor
    · intro hy
      exact ⟨F y, hy, F.symm_apply_apply y⟩
    · rintro ⟨y', hy', rfl⟩
      change F (F.symm y') ∈ Y
      rw [F.apply_symm_apply]
      exact hy'
  let e : EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    ⟨F.toLinearEquiv.toEquiv, F.continuous.measurable, F.symm.continuous.measurable⟩
  rw [← hpre]
  exact F.measurePreserving.setIntegral_preimage_emb e.measurableEmbedding f Y

/-- The reduction of an orientation-free diffusive chart to an oriented one: the selected transverse
partition integral is invariant under the reflected transverse coordinates. -/
theorem orientationTransportTransverseProfileIntegral {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)))
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (ε : ℝ) :
    GKEK.Internal.Diffusive.transverseProfileIntegral
        (fun y => G (F y)) (F.symm '' Y) ε =
      GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε := by
  unfold GKEK.Internal.Diffusive.transverseProfileIntegral
  exact orientationTransportSetIntegral F Y (fun y => Real.exp (-G y / ε))

private theorem orientationTransportBasisMapReindex
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {R : Type*} [Semiring R] {V W : Type*} [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (b : Module.Basis ι R V) (e : ι ≃ ι')
    (L : V ≃ₗ[R] W) : (b.map L).reindex e = (b.reindex e).map L := by
  ext i
  simp [Module.Basis.reindex_apply, Module.Basis.map_apply]

private noncomputable def orientationTransportPhaseBasis (d : ℕ) :
    OrthonormalBasis (Fin (2 * d)) ℝ (GKEK.Phase d) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin d) ℝ)).reindex
    (ekPhaseCoordinateIndexEquiv d)

private noncomputable def orientationTransportChartBasis (d : ℕ) (hd : 0 < d) :
    OrthonormalBasis (Fin (2 * d)) ℝ (GKEK.Chart (2 * d - 1)) :=
  ((OrthonormalBasis.singleton Unit ℝ).prod
    (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ)).reindex
      (ekChartCoordinateIndexEquiv d hd)

private theorem orientationTransportPhaseBasis_eq (d : ℕ) :
    (orientationTransportPhaseBasis d).toBasis = ekPhaseCoordinateBasis d := by
  simp only [orientationTransportPhaseBasis, OrthonormalBasis.reindex_toBasis,
    OrthonormalBasis.prod, Module.Basis.toBasis_toOrthonormalBasis]
  rw [orientationTransportBasisMapReindex]
  rfl

private theorem orientationTransportChartBasis_eq (d : ℕ) (hd : 0 < d) :
    (orientationTransportChartBasis d hd).toBasis = ekChartCoordinateBasis d hd := by
  simp only [orientationTransportChartBasis, OrthonormalBasis.reindex_toBasis,
    OrthonormalBasis.prod, Module.Basis.toBasis_toOrthonormalBasis]
  rw [orientationTransportBasisMapReindex]
  rw [OrthonormalBasis.toBasis_singleton]
  rfl

private noncomputable def orientationTransportChartCoordinateMap {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1))) :
    GKEK.Chart (2 * d - 1) ≃ₗ[ℝ] GKEK.Chart (2 * d - 1) := by
  let L : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))
  let T : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) ≃ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    (LinearEquiv.refl ℝ ℝ).prodCongr F.toLinearEquiv
  exact (L.trans T).trans L.symm

private theorem orientationTransportChartCoordinateMap_apply {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    orientationTransportChartCoordinateMap F (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2 (s, F y) := by
  simp [orientationTransportChartCoordinateMap, LinearEquiv.prodCongr_apply]

private theorem orientationTransportChartCoordinateMap_inner {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1))) :
    ∀ c c' : GKEK.Chart (2 * d - 1),
      inner ℝ (orientationTransportChartCoordinateMap F c)
        (orientationTransportChartCoordinateMap F c') = inner ℝ c c' := by
  intro c c'
  let s := (WithLp.ofLp c).1
  let y := (WithLp.ofLp c).2
  let t := (WithLp.ofLp c').1
  let y' := (WithLp.ofLp c').2
  have hc : c = WithLp.toLp 2 (s, y) := by
    apply (WithLp.ext_iff (p := 2)).2
    exact Prod.ext rfl rfl
  have hc' : c' = WithLp.toLp 2 (t, y') := by
    apply (WithLp.ext_iff (p := 2)).2
    exact Prod.ext rfl rfl
  rw [hc, hc', orientationTransportChartCoordinateMap_apply,
    orientationTransportChartCoordinateMap_apply]
  simp [WithLp.prod_inner_apply]

private noncomputable def orientationTransportChartCoordinateIsometry {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1))) :
    GKEK.Chart (2 * d - 1) ≃ₗᵢ[ℝ] GKEK.Chart (2 * d - 1) :=
  (orientationTransportChartCoordinateMap F).isometryOfInner
    (orientationTransportChartCoordinateMap_inner F)

private theorem orientationTransportChartCoordinateIsometry_apply {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    orientationTransportChartCoordinateIsometry F (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2 (s, F y) := by
  change orientationTransportChartCoordinateMap F (WithLp.toLp 2 (s, y)) = _
  exact orientationTransportChartCoordinateMap_apply F s y

private theorem orientationTransportChartCoordinateMap_det {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1))) :
    LinearMap.det (orientationTransportChartCoordinateMap F).toLinearMap =
      LinearMap.det F.toLinearEquiv.toLinearMap := by
  let L : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))
  let T : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) ≃ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    (LinearEquiv.refl ℝ ℝ).prodCongr F.toLinearEquiv
  have hraw : LinearEquiv.det T = LinearEquiv.det F.toLinearEquiv := by
    apply Units.ext
    simp [T, LinearMap.det_prodMap]
  have hconj : LinearEquiv.det ((L.trans T).trans L.symm) = LinearEquiv.det T := by
    simpa using LinearEquiv.det_conj T L.symm
  have hdet : LinearEquiv.det (orientationTransportChartCoordinateMap F) =
      LinearEquiv.det F.toLinearEquiv := by
    simpa [orientationTransportChartCoordinateMap, L, T] using hconj.trans hraw
  simpa only [LinearEquiv.coe_det] using congrArg (fun u : ℝˣ => (u : ℝ)) hdet

private theorem orientationTransportFrameDeterminant_comp {d : ℕ} (hd0 : 0 < d)
    (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1))) :
    ekFrameDeterminant hd0 n (E.comp F.toLinearIsometry) =
      ekFrameDeterminant hd0 n E * LinearMap.det F.toLinearEquiv.toLinearMap := by
  let T := orientationTransportChartCoordinateMap F
  have hcomp : ekFrameMap n (E.comp F.toLinearIsometry) =
      (ekFrameMap n E).comp T.toLinearMap := by
    ext c
    let s := (WithLp.ofLp c).1
    let y := (WithLp.ofLp c).2
    have hc : c = WithLp.toLp 2 (s, y) := by
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext rfl rfl
    rw [hc]
    simp [ekFrameMap, T, orientationTransportChartCoordinateMap_apply]
  have hmat : LinearMap.toMatrix (ekChartCoordinateBasis d hd0)
      (ekPhaseCoordinateBasis d) (ekFrameMap n (E.comp F.toLinearIsometry)) =
      LinearMap.toMatrix (ekChartCoordinateBasis d hd0)
        (ekPhaseCoordinateBasis d) (ekFrameMap n E) *
      LinearMap.toMatrix (ekChartCoordinateBasis d hd0)
        (ekChartCoordinateBasis d hd0) T.toLinearMap := by
    rw [hcomp]
    exact LinearMap.toMatrix_comp (ekChartCoordinateBasis d hd0)
      (ekChartCoordinateBasis d hd0) (ekPhaseCoordinateBasis d) (ekFrameMap n E)
      T.toLinearMap
  unfold ekFrameDeterminant
  rw [hmat, Matrix.det_mul, LinearMap.det_toMatrix (ekChartCoordinateBasis d hd0)
    T.toLinearMap, orientationTransportChartCoordinateMap_det]

private theorem orientationTransportIsometryIntegral {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (Q : X ≃ₗᵢ[ℝ] X) (Y : Set X) (f : X → ℝ) :
    ∫ x in Q.symm '' Y, f (Q x) ∂(volume : Measure X) =
      ∫ x in Y, f x ∂(volume : Measure X) := by
  have hpre : Q ⁻¹' Y = Q.symm '' Y := by
    ext x
    constructor
    · intro hx
      exact ⟨Q x, hx, Q.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  let e : X ≃ᵐ X := Q.toMeasurableEquiv
  rw [← hpre]
  exact (LinearIsometryEquiv.measurePreserving Q).setIntegral_preimage_emb
    e.measurableEmbedding f Y

private theorem orientationTransportMeasurePreservingLIntegral {X : Type*}
    [MeasurableSpace X] (e : X ≃ᵐ X) (μ : Measure X)
    (hμ : MeasurePreserving e μ μ) (Y : Set X) (f : X → ENNReal)
    (hf : Measurable f) :
    ∫⁻ x in e.symm '' Y, f (e x) ∂μ = ∫⁻ x in Y, f x ∂μ := by
  let S := e.symm '' Y
  have hpre : e ⁻¹' Y = S := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hrestrict : μ.restrict Y = Measure.map e (μ.restrict S) := by
    calc
      μ.restrict Y = (Measure.map e μ).restrict Y := by rw [hμ.map_eq]
      _ = Measure.map e (μ.restrict (e ⁻¹' Y)) := e.measurableEmbedding.restrict_map μ Y
      _ = Measure.map e (μ.restrict S) := by rw [hpre]
  change (∫⁻ x, f (e x) ∂μ.restrict S) = ∫⁻ x, f x ∂μ.restrict Y
  rw [hrestrict]
  exact (MeasureTheory.lintegral_map hf e.measurable).symm

private theorem orientationTransportDistP {d : ℕ}
    (U : GKEK.Pos d → ℝ) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Q : GKEK.Chart (2 * d - 1) ≃ₗᵢ[ℝ] GKEK.Chart (2 * d - 1))
    (A B : Set (GKEK.Phase d)) (ε : ℝ) :
    GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε =
      GKEK.Raw.distP U
        ((Q.toContinuousLinearEquiv.trans P).symm :
          GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε := by
  have hInv (x : GKEK.Phase d) :
      (Q.toContinuousLinearEquiv.trans P).symm x = Q.symm (P.symm x) := by
    simp
  unfold GKEK.Raw.distP
  congr 1
  funext σ
  congr 1
  funext t
  simp [hInv]

private theorem orientationTransportCutP {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d) =
      (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Q : GKEK.Chart (2 * d - 1) ≃ₗᵢ[ℝ] GKEK.Chart (2 * d - 1))
    (A B : Set (GKEK.Phase d)) (ε : ℝ) :
    GKEK.cutP hd U (Q.toContinuousLinearEquiv.trans P) A B ε =
      GKEK.cutP hd U P A B ε := by
  have hInv (x : GKEK.Phase d) :
      (Q.toContinuousLinearEquiv.trans P).symm x = Q.symm (P.symm x) := by simp
  have hApply (c : GKEK.Chart (2 * d - 1)) :
      (Q.toContinuousLinearEquiv.trans P) c = P (Q c) := rfl
  have hham : Continuous (GKEK.ham U) := by
    have hq : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
      let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
      have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
        L.lipschitzWith.locallyLipschitz
      simpa [L, GKEK.Phase.q] using hL
    have hp : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
      let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
      have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
        L.lipschitzWith.locallyLipschitz
      simpa [L, GKEK.Phase.p] using hL
    have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
      LipschitzWith.of_dist_le_mul fun p q => by
        rw [Real.dist_eq]
        simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
    have hkinetic : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      have hnormLip := hnorm.locallyLipschitz.comp hp
      have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
      have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
      simpa [Function.comp_def] using
        hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUlip.comp hq).continuous.add hkinetic.continuous
  have hmeas (Sg : Set (GKEK.Phase d)) :
      Measurable (fun c : GKEK.Chart (2 * d - 1) =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U (P c) / ε))) := by
    exact (ENNReal.continuous_ofReal.comp <|
      Real.continuous_exp.comp <|
        (continuous_neg.comp (hham.comp P.continuous)).div_const ε).measurable
  unfold GKEK.cutP
  apply iInf_congr
  intro Sg
  apply iInf_congr
  intro hSg
  have hset :
      (Q.toContinuousLinearEquiv.trans P).symm '' Sg =
        Q.symm '' (P.symm '' Sg) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨P.symm x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨c, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
  rw [hset]
  exact orientationTransportMeasurePreservingLIntegral Q.toMeasurableEquiv
    (μHE[2 * d - 1] : Measure (GKEK.Chart (2 * d - 1)))
    (Q.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (2 * d - 1))
    (P.symm '' Sg) (fun c => ENNReal.ofReal (Real.exp (-GKEK.ham U (P c) / ε)))
    (hmeas Sg)

private theorem orientationTransportCapDiff {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d) =
      (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Q : GKEK.Chart (2 * d - 1) ≃ₗᵢ[ℝ] GKEK.Chart (2 * d - 1))
    (Hs a : ℝ) (A B : Set (GKEK.Phase d)) (ε : ℝ) :
    GKEK.capDiff hd U (Q.toContinuousLinearEquiv.trans P) Hs a A B ε =
      GKEK.capDiff hd U P Hs a A B ε := by
  simp [GKEK.capDiff, orientationTransportCutP hd U hUlip P Q A B ε,
    orientationTransportDistP U P Q A B ε]

private theorem orientationTransportEndFace {d : ℕ}
    (z : GKEK.Phase d)
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)))
    (P P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (s : ℝ)
    (hP' : ∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y))) :
    (fun c => z + P' c) '' chartPairSet ({s} ×ˢ closure (F.symm '' Y)) =
      (fun c => z + P c) '' chartPairSet ({s} ×ˢ closure Y) := by
  let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := ({s}, closure Y)
  let I' : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    ({s}, closure (F.symm '' Y))
  have hclosure : closure (F.symm '' Y) = F.symm '' closure Y := by
    exact (F.symm.toIsometryEquiv.toHomeomorph.image_closure Y).symm
  have hI : I' = (I.1, F.symm '' I.2) := by
    exact Prod.ext (by simp [I, I']) (by simpa [I, I'] using hclosure)
  exact orientationTransportBridgeImage z F P P' I I' hP' hI

/- The selected-profile definitions unfold to `Classical.choose` chains whose stored bodies
differ from theorem-stated chains (auxiliary proofs and `let`/`have` binders), which makes
direct defeq checks between them very slow. These bridges state each chain once, closed by
`dsimp only` after unfolding; rewriting the stored source clauses backwards with them compares
stored statements only. -/
private theorem encRadiusChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS = Classical.choose hS.profiles := by
  delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
  dsimp only

private theorem encLongChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS =
      Classical.choose (Classical.choose_spec hS.profiles) := by
  delta GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
  dsimp only

private theorem encTransChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS =
      Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles)) := by
  delta GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
  dsimp only

private theorem encModulusChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS =
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec hS.profiles))) := by
  delta GKEK.Internal.Diffusive.selectedSaddleProfileModulus
  dsimp only

-- The source geometry witness contains deeply nested compactness and component-access clauses;
-- it needs between 100k and 200k heartbeats, so the override keeps a twofold margin.
set_option maxHeartbeats 400000 in
private theorem orientationTransportProfileGeometrySources {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I)
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)))
    (E' : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I' : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hE' : ∀ y, E' y = E (F y))
    (hP' : ∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y)))
    (hI' : I' = (I.1, F.symm '' I.2)) :
    GKEK.Internal.Diffusive.DiffusiveProfileSource hd U γ qa qb z n E' P' Hs a rs
      (GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS) I'
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS)
      (fun y => GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS (F y))
      (GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS) ∧
    GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E' P' Hs a rs
      (GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS) I'
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS)
      (fun y => GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS (F y))
      (GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS) := by
  classical
  let r₀ := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS
  let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS
  let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS
  let ω := GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS
  have hgchoose : GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS =
      Classical.choose (Classical.choose_spec hS.profiles) := by
    delta GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
    rfl
  let G' : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => G (F y)
  have h1 : 0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ ∀ s, 0 ≤ g s := by
    simpa [r₀, g, G] using GKEK.Internal.Diffusive.selectedSaddleProfileAssumptions hS
  have h2 : (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r₀} := by
    simpa [r₀, g, G] using GKEK.Internal.Diffusive.selectedSaddleProfileTail4 hS
  have h3 : Bornology.IsBounded {y | G y < r₀} ∧ Hs = GKEK.ham U z ∧
      MonotoneOn ω (Icc 0 r₀) ∧ ∀ t ∈ Icc 0 r₀, 0 ≤ ω t := by
    rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail8 hS with
      ⟨hGBoundedRaw, hHs, hωmonoRaw, hωnonnegRaw⟩
    rw [← encTransChooseEq hS, ← encRadiusChooseEq hS] at hGBoundedRaw
    rw [← encModulusChooseEq hS, ← encRadiusChooseEq hS] at hωmonoRaw hωnonnegRaw
    exact ⟨hGBoundedRaw, hHs, hωmonoRaw, hωnonnegRaw⟩
  have h4 : ω 0 = 0 ∧ Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧
      (∀ s y, g s < r₀ → G y < r₀ →
        |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
          ω (g s) + ω (G y)) ∧ 0 < rs := by
    rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail12 hS with
      ⟨hωzeroRaw, hωtendRaw, hremboundRaw, hrs⟩
    rw [← encModulusChooseEq hS] at hωzeroRaw hωtendRaw
    rw [← encModulusChooseEq hS, ← encTransChooseEq hS, ← encLongChooseEq hS,
      ← encRadiusChooseEq hS] at hremboundRaw
    exact ⟨hωzeroRaw, hωtendRaw, hremboundRaw, hrs⟩
  rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail16 hS with
    ⟨h4rsRaw, hωboundRaw, hIraw, hglobalRaw⟩
  rw [← encRadiusChooseEq hS] at h4rsRaw
  rw [← encModulusChooseEq hS] at hωboundRaw
  rw [← encTransChooseEq hS, ← encLongChooseEq hS] at hIraw
  have h4rs : 4 * rs < r₀ := h4rsRaw
  have hωbound : ∀ t ∈ Icc 0 (4 * rs), ω t ≤ t / 8 := hωboundRaw
  have hIold : I = ({s | g s < 4 * rs}, {y | G y < rs}) := hIraw
  rcases h1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases h2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases h3 with ⟨hGBounded, hHs, hωmono, hωnonneg⟩
  rcases h4 with ⟨hωzero, hωtend, hrembound, hrs⟩
  have hG'conv : ConvexOn ℝ univ G' := by
    simpa [G', Function.comp_def] using
      hGconv.comp_linearMap F.toLinearIsometry.toLinearMap
  have hG'nonneg : ∀ y, 0 ≤ G' y := fun y => hGnonneg (F y)
  have hG'zero : G' 0 = 0 := by simp [G', hGzero]
  have hG'bounded : Bornology.IsBounded {y | G' y < r₀} := by
    have himage : F.symm '' {y | G y < r₀} = {y | G' y < r₀} := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hxf : x = F y := by simpa using congrArg F hxy
        rw [hxf] at hx
        simpa [G'] using hx
      · intro hy
        refine ⟨F y, ?_, ?_⟩
        · simpa [G'] using hy
        · simp
    rw [← himage]
    exact hGBounded.image F.symm.toContinuousLinearMap
  have hInew : I' = ({s | g s < 4 * rs}, {y | G' y < rs}) := by
    rw [hI']
    rw [hIold]
    congr 1
    change F.symm '' {y | G y < rs} = {y | G (F y) < rs}
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hxf : x = F y := by simpa using congrArg F hxy
      rw [hxf] at hx
      exact hx
    · intro hy
      exact ⟨F y, hy, by simp⟩
  have hbridge := orientationTransportBridgeImage z F P P' I I' hP' hI'
  rcases hS.chart with ⟨hn, hnp, hEorth, ha, hP⟩
  have hprof : GKEK.Internal.Diffusive.DiffusiveProfileSource hd U γ qa qb z n E' P'
      Hs a rs r₀ I' g G' ω := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hn, hnp, ?_, ha, ?_⟩
      · intro y
        rw [hE']
        exact hEorth (F y)
      · intro s y
        rw [hP', hP, ← hE' y]
    · exact ⟨hr₀, hgconv, hG'conv, hgnonneg⟩
    · exact ⟨hG'nonneg, hgzero, hG'zero, hgbounded⟩
    · exact ⟨hG'bounded, hHs, hωmono, hωnonneg⟩
    · refine ⟨hωzero, hωtend, ?_, hrs⟩
      intro s y hs hy
      rw [hP']
      simpa [G'] using hrembound s (F y) hs hy
    · exact ⟨h4rs, hωbound, hInew⟩
  have hgeom : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E' P'
      Hs a rs r₀ I' g G' ω := by
    refine ⟨hprof.chart, hprof.profiles1, hprof.profiles2, hprof.profiles3,
      hprof.profiles4, ?_⟩
    refine ⟨h4rs, hωbound, hInew, ?_⟩
    rcases hglobalRaw with ⟨hqaN, hqbN, hmin, haccess, hsep⟩
    rcases haccess with ⟨δ₀, hδ₀, sm, sp, hIopen, hleft, hRight⟩
    let Nold : Set (GKEK.Phase d) :=
      (fun c => z + P c) '' (WithLp.toLp 2 '' (I.1 ×ˢ I.2))
    let Nnew : Set (GKEK.Phase d) :=
      (fun c => z + P' c) '' (WithLp.toLp 2 '' (I'.1 ×ˢ I'.2))
    have hN : Nnew = Nold := by
      change (fun c => z + P' c) '' chartPairSet (I'.1 ×ˢ I'.2) =
        (fun c => z + P c) '' chartPairSet (I.1 ×ˢ I.2)
      exact hbridge
    have hEnd (s : ℝ) :
        (fun c => z + P' c) '' chartPairSet ({s} ×ˢ closure I'.2) =
          (fun c => z + P c) '' chartPairSet ({s} ×ˢ closure I.2) := by
      rw [show I'.2 = F.symm '' I.2 from congrArg Prod.snd hI']
      exact orientationTransportEndFace z F P P' I.2 s hP'
    have hIopen' : I'.1 = Set.Ioo sm sp := by
      simpa [hI'] using hIopen
    have hleft' :
        (fun c => z + P' c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure I'.2)) ⊆
          connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qa 0) := by
      rw [show (fun c => z + P' c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure I'.2)) =
        (fun c => z + P c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure I.2)) by
          simpa [chartPairSet] using hEnd sm]
      exact hleft
    have hRight' :
        (fun c => z + P' c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure I'.2)) ⊆
          connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qb 0) := by
      rw [show (fun c => z + P' c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure I'.2)) =
        (fun c => z + P c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure I.2)) by
          simpa [chartPairSet] using hEnd sp]
      exact hRight
    let Ws : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rs / 8}
    let Ic : Set ℝ := {s | g s < rs / 8}
    let IcOld : Set ℝ :=
      {s | Classical.choose (Classical.choose_spec hS.profiles) s < rs / 8}
    let AN : Set (GKEK.Phase d) := {GKEK.Phase.mk qa 0} ∪
      {x ∈ frontier Nnew ∩ Ws | ∀ s ∈ Ic, inner ℝ n (x - z) ≤ s}
    let BN : Set (GKEK.Phase d) := {GKEK.Phase.mk qb 0} ∪
      {x ∈ frontier Nnew ∩ Ws | ∀ s ∈ Ic, s ≤ inner ℝ n (x - z)}
    let ANold : Set (GKEK.Phase d) := {GKEK.Phase.mk qa 0} ∪
      {x ∈ frontier Nold ∩ Ws | ∀ s ∈ IcOld, inner ℝ n (x - z) ≤ s}
    let BNold : Set (GKEK.Phase d) := {GKEK.Phase.mk qb 0} ∪
      {x ∈ frontier Nold ∩ Ws | ∀ s ∈ IcOld, s ≤ inner ℝ n (x - z)}
    have hIc : Ic = IcOld := by
      ext s
      change GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS s < rs / 8 ↔
        Classical.choose (Classical.choose_spec hS.profiles) s < rs / 8
      rw [hgchoose]
    have hAN : AN = ANold := by
      ext x
      simp only [AN, ANold, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Set.mem_inter_iff, hN, hIc]
    have hBN : BN = BNold := by
      ext x
      simp only [BN, BNold, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Set.mem_inter_iff, hN, hIc]
    have hsep' : ∀ x ∈ Ws \ closure Nnew,
        ¬ ((closure (connectedComponentIn (Ws \ closure Nnew) x) ∩ AN).Nonempty ∧
            (closure (connectedComponentIn (Ws \ closure Nnew) x) ∩ BN).Nonempty) := by
      simpa only [Ws, Nnew, Nold, hN, AN, ANold, hAN, BN, BNold, hBN,
        chartPairSet] using hsep
    exact ⟨by simpa [Nnew, Nold, hN, chartPairSet] using hqaN,
      by simpa [Nnew, Nold, hN, chartPairSet] using hqbN,
      hmin, ⟨δ₀, hδ₀, sm, sp, hIopen', hleft', hRight'⟩, hsep'⟩
  exact ⟨hprof, hgeom⟩

private theorem orientationTransportOldDefectIntegrableAt {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs r₀ rs : ℝ)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (δ ε : ℝ)
    (hprofiles : ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r₀} ∧ Bornology.IsBounded {y | G y < r₀})
    (_hr₀ : 0 < r₀) (hrs : 0 < rs ∧ 4 * rs < r₀)
    (hδ : 0 < δ) (hsmall : 2 * δ < r₀) (_hε : 0 < ε) :
    Integrable (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      Real.exp (-(G c.2 +
        (GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hs - g c.1 + G c.2))) / ε) *
        |deriv (fun s => GKEK.ham U (z + P (WithLp.toLp 2 (s, c.2))) -
          (Hs - g s + G c.2)) c.1|)
      (volume.restrict ({s | g s < 2 * δ} ×ˢ {y | G y < rs})) := by
  classical
  rcases hprofiles with ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero,
    hgbounded, hGBounded⟩
  let E := EuclideanSpace ℝ (Fin (2 * d - 1))
  let R : ℝ → E → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  let F : ℝ × E → ℝ := fun c => R c.1 c.2
  let A : Set ℝ := {s | g s < 2 * δ}
  let Y : Set E := {y | G y < rs}
  let W : Set (ℝ × E) := A ×ˢ Y
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hAopen : IsOpen A := by
    change IsOpen (g ⁻¹' Iio (2 * δ))
    exact isOpen_Iio.preimage hgcont
  have hYopen : IsOpen Y := by
    change IsOpen (G ⁻¹' Iio rs)
    exact isOpen_Iio.preimage hGcont
  have hsmallY : rs < r₀ := by nlinarith [hrs.2]
  have hAbounded : Bornology.IsBounded A := by
    apply hgbounded.subset
    intro s hs
    exact lt_trans hs hsmall
  have hYbounded : Bornology.IsBounded Y := by
    apply hGBounded.subset
    intro y hy
    exact lt_trans hy hsmallY
  have hWopen : IsOpen W := hAopen.prod hYopen
  have hWbounded : Bornology.IsBounded W := hAbounded.prod hYbounded
  have hWcompact : IsCompact (closure W) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hWbounded.closure⟩
  have hqLip : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.q] using hL
  have hpLip : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.p] using hL
  have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Real.dist_eq]
      simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
  have hkinetic : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hnormLip := hnorm.locallyLipschitz.comp hpLip
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    simpa [Function.comp_def] using
      hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
  have hhamLip : LocallyLipschitz (GKEK.ham U) := by
    change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUlip.comp hqLip).add hkinetic
  have hchartLip : LocallyLipschitz (fun c : ℝ × E => z + P (WithLp.toLp 2 c)) := by
    let L : (ℝ × E) →L[ℝ] GKEK.Phase d :=
      P.toContinuousLinearMap.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
    have hL : LocallyLipschitz (fun c : ℝ × E => z + L c) :=
      (LocallyLipschitz.const z).add L.lipschitzWith.locallyLipschitz
    simpa [L, WithLp.prodContinuousLinearEquiv_symm_apply] using hL
  have hgMapLip : LocallyLipschitz (fun c : ℝ × E => g c.1) := by
    have hfst : LocallyLipschitz (fun c : ℝ × E => c.1) := by
      exact (show ContDiff ℝ 1 (fun c : ℝ × E => c.1) by fun_prop).locallyLipschitz
    exact hgconv.locallyLipschitz.comp hfst
  have hGMapLip : LocallyLipschitz (fun c : ℝ × E => G c.2) := by
    have hsnd : LocallyLipschitz (fun c : ℝ × E => c.2) := by
      exact (show ContDiff ℝ 1 (fun c : ℝ × E => c.2) by fun_prop).locallyLipschitz
    exact hGconv.locallyLipschitz.comp hsnd
  have hRlip : LocallyLipschitz F := by
    change LocallyLipschitz (fun c : ℝ × E =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hs - g c.1 + G c.2))
    exact (hhamLip.comp hchartLip).sub
      ((LocallyLipschitz.const Hs).sub hgMapLip |>.add hGMapLip)
  have hRcont : Continuous F := hRlip.continuous
  have hLipOn : LocallyLipschitzOn (closure W) F :=
    (locallyLipschitzOn_univ.mpr hRlip).mono (subset_univ _)
  obtain ⟨C, hRLipC⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hWcompact hLipOn
  have hderivBound : ∀ c ∈ W, |deriv (fun s => R s c.2) c.1| ≤ C := by
    intro c hc
    let ℓ : ℝ → (ℝ × E) := fun s => (s, c.2)
    let Ls : Set ℝ := ℓ ⁻¹' W
    have hLsopen : IsOpen Ls := hWopen.preimage (continuous_id.prodMk continuous_const)
    have hLs : c.1 ∈ Ls := by
      change (c.1, c.2) ∈ W
      exact hc
    have hLsn : Ls ∈ 𝓝 c.1 := hLsopen.mem_nhds hLs
    have hlineLip : LipschitzOnWith C (fun s => F (ℓ s)) Ls := by
      intro s hs t ht
      have hbound := hRLipC (subset_closure hs) (subset_closure ht)
      simpa [F, ℓ, Prod.edist_eq] using hbound
    have hnormDeriv := norm_deriv_le_of_lipschitzOn hLsn hlineLip
    simpa [R, F, ℓ, Real.norm_eq_abs] using hnormDeriv
  have hexpBound : ∃ Cexp : ℝ, ∀ c ∈ W,
      Real.exp (-(G c.2 + R c.1 c.2) / ε) ≤ Cexp := by
    have hbase : Continuous (fun c : ℝ × E => G c.2 + F c) :=
      (hGcont.comp continuous_snd).add hRcont
    have hexp : Continuous (fun c : ℝ × E => Real.exp (-(G c.2 + F c) / ε)) :=
      Real.continuous_exp.comp ((continuous_neg.comp hbase).div_const ε)
    obtain ⟨B, hB⟩ := (hWcompact.image hexp).bddAbove
    refine ⟨max B 0, fun c hc => ?_⟩
    exact le_trans (hB ⟨c, subset_closure hc, rfl⟩) (le_max_left _ _)
  obtain ⟨Cexp, hCexp⟩ := hexpBound
  have hCexpNonneg : 0 ≤ Cexp := by
    have h0W : (0, 0) ∈ W := by
      constructor
      · change g 0 < 2 * δ
        rw [hgzero]
        linarith
      · change G 0 < rs
        rw [hGzero]
        exact hrs.1
    exact le_trans (Real.exp_pos _).le (hCexp (0, 0) h0W)
  have hWfinite : volume W ≠ ∞ := hWbounded.measure_lt_top.ne
  have hderivMeas : Measurable (fun c : ℝ × E => deriv (fun s => R s c.2) c.1) := by
    let f : E → ℝ → ℝ := fun y s => R s y
    have hf : Continuous f.uncurry := by
      change Continuous (fun p : E × ℝ => F (p.2, p.1))
      exact hRcont.comp continuous_swap
    have h := (measurable_deriv_with_param hf).comp measurable_swap
    change Measurable (fun c : ℝ × E => deriv (fun s => R s c.2) c.1)
    simpa [f, R, Function.comp_def] using h
  have hintegrandMeas : Measurable (fun c : ℝ × E =>
      Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|) := by
    have hbase : Continuous (fun c : ℝ × E => G c.2 + F c) :=
      (hGcont.comp continuous_snd).add hRcont
    exact (Real.continuous_exp.measurable.comp
      ((continuous_neg.comp hbase).div_const ε).measurable).mul hderivMeas.abs
  have hbound : ∀ᵐ c ∂(volume.restrict W),
      ‖Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|‖ ≤ Cexp * C := by
    exact (ae_restrict_iff' hWopen.measurableSet).2 <| Eventually.of_forall fun c hc => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
      exact mul_le_mul (hCexp c hc) (hderivBound c hc) (abs_nonneg _) hCexpNonneg
  have hInt : IntegrableOn
      (fun c : ℝ × E => Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|) W volume :=
    Measure.integrableOn_of_bounded hWfinite hintegrandMeas.aestronglyMeasurable hbound
  simpa [R, W] using hInt.integrable

private theorem orientationTransportChartPairImage {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)))
    (J : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    (orientationTransportChartCoordinateIsometry F).symm ''
        chartPairSet (J ×ˢ Y) = chartPairSet (J ×ˢ (F.symm '' Y)) := by
  ext c
  constructor
  · rintro ⟨c', hc', rfl⟩
    rcases hc' with ⟨v, hv, rfl⟩
    rcases v with ⟨s, y⟩
    rcases (by simpa using hv : s ∈ J ∧ y ∈ Y) with ⟨hs, hy⟩
    refine ⟨(s, F.symm y), ?_, ?_⟩
    · exact ⟨hs, ⟨y, hy, rfl⟩⟩
    · apply (orientationTransportChartCoordinateIsometry F).injective
      rw [(orientationTransportChartCoordinateIsometry F).apply_symm_apply,
        orientationTransportChartCoordinateIsometry_apply,
        F.apply_symm_apply]
  · rintro ⟨v, hv, rfl⟩
    rcases v with ⟨s, y⟩
    rcases (by simpa using hv : s ∈ J ∧ y ∈ F.symm '' Y) with ⟨hs, ⟨y', hy', rfl⟩⟩
    refine ⟨WithLp.toLp 2 (s, y'), ?_, ?_⟩
    · exact ⟨(s, y'), ⟨hs, hy'⟩, rfl⟩
    · apply (orientationTransportChartCoordinateIsometry F).injective
      rw [(orientationTransportChartCoordinateIsometry F).apply_symm_apply,
        orientationTransportChartCoordinateIsometry_apply,
        F.apply_symm_apply]

private theorem orientationTransportPairSetIntegral {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)))
    (J : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (f : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) :
    ∫ c in J ×ˢ (F.symm '' Y), f (c.1, F c.2) ∂(volume : Measure (ℝ ×
      EuclideanSpace ℝ (Fin (2 * d - 1)))) =
    ∫ c in J ×ˢ Y, f c ∂(volume : Measure (ℝ ×
      EuclideanSpace ℝ (Fin (2 * d - 1)))) := by
  let E := EuclideanSpace ℝ (Fin (2 * d - 1))
  let C := GKEK.Chart (2 * d - 1)
  let Q := orientationTransportChartCoordinateIsometry F
  let e : (ℝ × E) ≃ᵐ C := MeasurableEquiv.toLp 2 (ℝ × E)
  have hvol : MeasurePreserving (WithLp.toLp 2 : (ℝ × E) → C) volume volume :=
    WithLp.volume_preserving_toLp (U := ℝ) (V := E)
  have himg := orientationTransportChartPairImage F J Y
  let fC : C → ℝ := fun c => f (WithLp.ofLp c)
  let fpre : C → ℝ := fun c => f ((WithLp.ofLp c).1, F (WithLp.ofLp c).2)
  have hpre (S : Set (ℝ × E)) :
      (WithLp.toLp 2 : (ℝ × E) → C) ⁻¹' chartPairSet S = S := by
    ext c
    simp [chartPairSet]
  have hQcoord (c : C) :
      Q c = WithLp.toLp 2 ((WithLp.ofLp c).1, F (WithLp.ofLp c).2) := by
    rw [← WithLp.toLp_ofLp (p := 2) c]
    exact orientationTransportChartCoordinateIsometry_apply F _ _
  calc
    ∫ c in J ×ˢ (F.symm '' Y), f (c.1, F c.2) ∂(volume : Measure (ℝ × E))
        = ∫ c in chartPairSet (J ×ˢ (F.symm '' Y)), fC (Q c) ∂(volume : Measure C) := by
          have h := hvol.setIntegral_preimage_emb e.measurableEmbedding fpre
            (chartPairSet (J ×ˢ (F.symm '' Y)))
          rw [hpre (J ×ˢ (F.symm '' Y))] at h
          simpa [fpre, fC, WithLp.ofLp_toLp, hQcoord] using h
    _ = ∫ c in chartPairSet (J ×ˢ Y), fC c ∂(volume : Measure C) := by
          rw [← himg]
          exact orientationTransportIsometryIntegral Q (chartPairSet (J ×ˢ Y)) fC
    _ = ∫ c in J ×ˢ Y, f c ∂(volume : Measure (ℝ × E)) := by
          have h := hvol.setIntegral_preimage_emb e.measurableEmbedding fC
            (chartPairSet (J ×ˢ Y))
          rw [hpre (J ×ˢ Y)] at h
          simpa [fC, WithLp.ofLp_toLp] using h.symm

private theorem orientationTransportDefectSpec {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I)
    (F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)))
    (P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I' : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hP' : ∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y)))
    (hI' : I' = (I.1, F.symm '' I.2)) :
    GKEK.Internal.Diffusive.saddleDefectSpec (U := U) (z := z) (P := P')
      (Hs := Hs) (I := I')
      (GKEK.Internal.Diffusive.selectedSaddleDefectScale hS)
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS)
      (fun y => GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS (F y)) := by
  classical
  let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS
  let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS
  let δ := GKEK.Internal.Diffusive.selectedSaddleDefectScale hS
  let R := GKEK.Internal.Diffusive.selectedSaddleRemainder hS
  let Rnew : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P' (WithLp.toLp 2 (s, y))) - (Hs - g s + G (F y))
  have hOld := GKEK.Internal.Diffusive.selectedSaddleDefectScale_spec hS
  unfold GKEK.Internal.Diffusive.saddleDefectSpec at hOld ⊢
  rcases hOld with ⟨hδpos, hδmono, hδtend, hδratio, hOldO⟩
  refine ⟨hδpos, hδmono, hδtend, hδratio, ?_⟩
  have hRpoint : ∀ s y, Rnew s y = R s (F y) := by
    intro s y
    simp [Rnew, R, g, G, GKEK.Internal.Diffusive.selectedSaddleRemainder, hP']
  have hleft (ε : ℝ) :
      (∫ c in ({s | g s < 2 * δ ε} ×ˢ (F.symm '' I.2)),
        Real.exp (-(G (F c.2) + Rnew c.1 c.2) / ε) *
          |deriv (fun s => Rnew s c.2) c.1| ∂volume) =
      ∫ c in ({s | g s < 2 * δ ε} ×ˢ I.2),
        Real.exp (-(G c.2 + R c.1 c.2) / ε) *
          |deriv (fun s => R s c.2) c.1| ∂volume := by
    simp_rw [hRpoint]
    simpa using orientationTransportPairSetIntegral F {s | g s < 2 * δ ε} I.2
      (fun c => Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|)
  have hL :
      (fun ε => ∫ c in ({s | g s < 2 * δ ε} ×ˢ I'.2),
        Real.exp (-((fun y => G (F y)) c.2 + Rnew c.1 c.2) / ε) *
          |deriv (fun s => Rnew s c.2) c.1| ∂volume) =
      (fun ε => ∫ c in ({s | g s < 2 * δ ε} ×ˢ I.2),
        Real.exp (-(G c.2 + R c.1 c.2) / ε) *
          |deriv (fun s => R s c.2) c.1| ∂volume) := by
    funext ε
    have hI : I'.2 = F.symm '' I.2 := congrArg Prod.snd hI'
    rw [hI]
    exact hleft ε
  have hR :
      (fun ε => ε * ∫ y in I'.2,
        Real.exp (-((fun y => G (F y)) y) / ε)) =
      (fun ε => ε * ∫ y in I.2, Real.exp (-G y / ε)) := by
    funext ε
    have hI2 : I'.2 = F.symm '' I.2 := congrArg Prod.snd hI'
    rw [hI2]
    change ε * ∫ y in F.symm '' I.2, Real.exp (-G (F y) / ε) = _
    exact congrArg (fun x : ℝ => ε * x)
      (orientationTransportSetIntegral F I.2 (fun y => Real.exp (-G y / ε)))
  change (fun ε => ∫ c in ({s | g s < 2 * δ ε} ×ˢ I'.2),
      Real.exp (-((fun y => G (F y)) c.2 + Rnew c.1 c.2) / ε) *
        |deriv (fun s => Rnew s c.2) c.1| ∂volume) =o[nhdsWithin (0 : ℝ) (Ioi 0)]
    (fun ε => ε * ∫ y in I'.2, Real.exp (-G (F y) / ε))
  rw [hL, hR]
  simpa [g, G, δ, R, GKEK.Internal.Diffusive.selectedSaddleRemainder] using hOldO

private theorem orientationTransportFrameMapInner {d : ℕ} (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hn : ‖n‖ = 1) (hE : ∀ y, inner ℝ n (E y) = 0) :
    ∀ c c' : GKEK.Chart (2 * d - 1),
      inner ℝ (ekFrameMap n E c) (ekFrameMap n E c') = inner ℝ c c' := by
  intro c c'
  let s := (WithLp.ofLp c).1
  let y := (WithLp.ofLp c).2
  let t := (WithLp.ofLp c').1
  let y' := (WithLp.ofLp c').2
  have hc : inner ℝ c c' = s * t + inner ℝ y y' := by
    simp [WithLp.prod_inner_apply, s, y, t, y']
    ring
  have hnn : inner ℝ n n = 1 := by simp [hn]
  have hEn (u : EuclideanSpace ℝ (Fin (2 * d - 1))) : inner ℝ (E u) n = 0 := by
    rw [real_inner_comm, hE]
  have hFc (v : GKEK.Chart (2 * d - 1)) :
      ekFrameMap n E v = (WithLp.ofLp v).1 • n + E (WithLp.ofLp v).2 := by
    simp [ekFrameMap]
  rw [hFc c, hFc c']
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [hE y', hEn y, E.inner_map_map, hnn, hc]
  simp [s, y, t, y']
  ring

/-- The reduction of an orientation-free diffusive chart to an oriented one: an orthonormal frame
`(n,E)` has signed determinant `1` or `-1` in the fixed source coordinate bases. -/
theorem orientationTransportFrameDeterminantSign {d : ℕ} (hd0 : 0 < d)
    (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hn : ‖n‖ = 1) (hE : ∀ y, inner ℝ n (E y) = 0) :
    ekFrameDeterminant hd0 n E = 1 ∨ ekFrameDeterminant hd0 n E = -1 := by
  let M : GKEK.Chart (2 * d - 1) →ₗ[ℝ] GKEK.Phase d := ekFrameMap n E
  let MI : GKEK.Chart (2 * d - 1) →ₗᵢ[ℝ] GKEK.Phase d :=
    M.isometryOfInner (orientationTransportFrameMapInner n E hn hE)
  have hnorm : M.normDet = 1 := by simpa [MI, M] using MI.normDet_eq_one
  have hmatrix : |ekFrameDeterminant hd0 n E| = 1 := by
    have h := M.normDet_eq_norm_det_toMatrix
      (orientationTransportChartBasis d hd0) (orientationTransportPhaseBasis d)
    rw [orientationTransportChartBasis_eq d hd0,
      orientationTransportPhaseBasis_eq d] at h
    simpa [M, ekFrameDeterminant, Real.norm_eq_abs] using h.symm.trans hnorm
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hmatrix

private theorem orientationTransportChartShear {d : ℕ} (n w : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hn : ‖n‖ = 1) (hnw : inner ℝ n w = 1)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y) :
    ∃ S : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ] GKEK.Chart (2 * d - 1),
      P.toLinearMap = (ekFrameMap n E).comp S.toLinearMap ∧ S.det = 1 := by
  have hfirst (c : GKEK.Chart (2 * d - 1)) :
      (WithLp.ofLp c).1 = inner ℝ n (P c) := by
    rw [← WithLp.toLp_ofLp (p := 2) c, hP]
    simp [inner_add_right, inner_smul_right, hnw, hE]
  have hcoord : ∀ c, (WithLp.ofLp (P.symm c)).1 = inner ℝ n c := by
    intro c
    rw [hfirst, P.apply_symm_apply]
  have hfirst0 : (WithLp.ofLp (P.symm (w - n))).1 = 0 := by
    rw [hcoord]
    simp [inner_sub_right, hnw, hn]
  let y₀ : EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    (WithLp.ofLp (P.symm (w - n))).2
  have hc₀ : WithLp.toLp 2 (0, y₀) = P.symm (w - n) := by
    have hpair : (0, y₀) = WithLp.ofLp (P.symm (w - n)) := Prod.ext hfirst0.symm rfl
    rw [hpair, WithLp.toLp_ofLp]
  have hEy₀ : E y₀ = w - n := by
    have hP₀ := hP 0 y₀
    have hvalue : P (WithLp.toLp 2 (0, y₀)) = E y₀ := by simpa using hP₀
    rw [← hvalue, hc₀, P.apply_symm_apply]
  let f : GKEK.Chart (2 * d - 1) →ₗ[ℝ] GKEK.Phase d := ekFrameMap n E
  let ell : GKEK.Chart (2 * d - 1) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).toLinearMap
  let v : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (0, y₀)
  have hv : ell v = 0 := by simp [ell, v]
  let S : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ] GKEK.Chart (2 * d - 1) :=
    LinearEquiv.transvection hv
  have hFv : f v = w - n := by simp [f, v, ekFrameMap, hEy₀]
  have hFc (c : GKEK.Chart (2 * d - 1)) :
      f c = (WithLp.ofLp c).1 • n + E (WithLp.ofLp c).2 := by
    simp [f, ekFrameMap]
  have hPcomp : P.toLinearMap = f.comp S.toLinearMap := by
    ext c
    change P c = f (S c)
    let s := (WithLp.ofLp c).1
    let y := (WithLp.ofLp c).2
    have hc : c = WithLp.toLp 2 (s, y) := by
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext rfl rfl
    have hPc : P c = s • w + E y := by rw [hc]; exact hP s y
    rw [hPc, LinearEquiv.transvection.apply, f.map_add, f.map_smul, hFv, hFc]
    change s • w + E y = (s • n + E y) + ell c • (w - n)
    have hell : ell c = s := by simp [ell, s]
    rw [hell]
    module
  exact ⟨S, hPcomp, by simp [S, LinearEquiv.transvection.det_eq_one hv]⟩

/-- The reduction of an orientation-free diffusive chart to an oriented one: the signed chart
determinant equals that of its current-adapted orthonormal frame. -/
theorem orientationTransportChartDeterminantEqFrame {d : ℕ} (hd0 : 0 < d)
    (γ : ℝ) (hγ : 0 < γ) (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (a : ℝ)
    (hn : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (ha : a = γ * ‖n.p‖ ^ 2)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) =
      s • (a⁻¹ • GKEK.Mγ γ n) + E y) :
    ekChartDeterminant hd0 P = ekFrameDeterminant hd0 n E := by
  have hnormp : ‖n.p‖ ≠ 0 := norm_ne_zero_iff.mpr hnp
  have ha0 : a ≠ 0 := by rw [ha]; exact mul_ne_zero hγ.ne' (pow_ne_zero 2 hnormp)
  have hM : inner ℝ n (GKEK.Mγ γ n) = a := by
    rw [ha]
    simp [GKEK.Mγ, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm]
  let w : GKEK.Phase d := a⁻¹ • GKEK.Mγ γ n
  have hnw : inner ℝ n w = 1 := by
    change inner ℝ n (a⁻¹ • GKEK.Mγ γ n) = 1
    rw [inner_smul_right, hM]
    field_simp
  have hP' : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y := by
    simpa [w] using hP
  obtain ⟨S, hPcomp, hSdet⟩ := orientationTransportChartShear n w E P hn hnw hE hP'
  have hmat : LinearMap.toMatrix (ekChartCoordinateBasis d hd0)
      (ekPhaseCoordinateBasis d) P.toLinearMap =
        LinearMap.toMatrix (ekChartCoordinateBasis d hd0)
          (ekPhaseCoordinateBasis d) (ekFrameMap n E) *
        LinearMap.toMatrix (ekChartCoordinateBasis d hd0)
          (ekChartCoordinateBasis d hd0) S.toLinearMap := by
    rw [hPcomp]
    exact LinearMap.toMatrix_comp (ekChartCoordinateBasis d hd0)
      (ekChartCoordinateBasis d hd0) (ekPhaseCoordinateBasis d) (ekFrameMap n E)
      S.toLinearMap
  unfold ekChartDeterminant ekFrameDeterminant
  rw [hmat, Matrix.det_mul, LinearMap.det_toMatrix (ekChartCoordinateBasis d hd0)
    S.toLinearMap, ← LinearEquiv.coe_det S, hSdet]
  simp

/-- The reduction of an orientation-free diffusive chart to an oriented one: choose either the
identity or prescribed transverse reflection so the transported frame and chart are positively
oriented. -/
theorem orientationTransportOrientedChart {d : ℕ} (hd0 : 0 < d)
    (γ : ℝ) (hγ : 0 < γ) (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (a : ℝ)
    (hn : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (ha : a = γ * ‖n.p‖ ^ 2)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) =
      s • (a⁻¹ • GKEK.Mγ γ n) + E y) :
    ∃ F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (2 * d - 1)),
    ∃ E' : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
    ∃ P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
      (∀ y, E' y = E (F y)) ∧
      (∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y))) ∧
      (ekFrameDeterminant hd0 n E = 1 ∨ ekFrameDeterminant hd0 n E = -1) ∧
      ekChartDeterminant hd0 P = ekFrameDeterminant hd0 n E ∧
      ((∀ y, F y = y) ∨ ∀ y, F y = y -
        ((2 : ℝ) * inner ℝ y
          (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))) •
          EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) ∧
      ekFrameDeterminant hd0 n E' = 1 ∧ ekChartDeterminant hd0 P' = 1 := by
  classical
  have hframeSign := orientationTransportFrameDeterminantSign hd0 n E hn hE
  have hchart := orientationTransportChartDeterminantEqFrame hd0 γ hγ n E P a
    hn hnp hE ha hP
  by_cases hpos : ekFrameDeterminant hd0 n E = 1
  · let F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (2 * d - 1)) := LinearIsometryEquiv.refl ℝ _
    let E' : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d :=
      E.comp F.toLinearIsometry
    let Q := orientationTransportChartCoordinateIsometry F
    let P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d := Q.toContinuousLinearEquiv.trans P
    have hE' : ∀ y, E' y = E (F y) := by intro y; rfl
    have hP' : ∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y)) := by
      intro s y
      change P (orientationTransportChartCoordinateMap F (WithLp.toLp 2 (s, y))) = _
      rw [orientationTransportChartCoordinateMap_apply]
    have hshape : ∀ s y, P' (WithLp.toLp 2 (s, y)) =
        s • (a⁻¹ • GKEK.Mγ γ n) + E' y := by
      intro s y
      rw [hP', hP]
      rfl
    have hEorient : ekFrameDeterminant hd0 n E' = 1 := by
      rw [orientationTransportFrameDeterminant_comp]
      simp [hpos, F]
    have hEorth' : ∀ y, inner ℝ n (E' y) = 0 := by
      intro y
      rw [hE']
      exact hE (F y)
    have hPorient := orientationTransportChartDeterminantEqFrame hd0 γ hγ n E' P' a
      hn hnp hEorth' ha hshape
    refine ⟨F, E', P', hE', hP', hframeSign, hchart, Or.inl (by intro y; rfl),
      hEorient, ?_⟩
    simpa [hEorient] using hPorient

  · have hneg : ekFrameDeterminant hd0 n E = -1 := by
      rcases hframeSign with h | h
      · exact (hpos h).elim
      · exact h
    obtain ⟨F, hFdet, hFformula⟩ := orientationTransportReflection hd0
    let E' : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d :=
      E.comp F.toLinearIsometry
    let Q := orientationTransportChartCoordinateIsometry F
    let P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d := Q.toContinuousLinearEquiv.trans P
    have hE' : ∀ y, E' y = E (F y) := by intro y; rfl
    have hP' : ∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y)) := by
      intro s y
      change P (orientationTransportChartCoordinateMap F (WithLp.toLp 2 (s, y))) = _
      rw [orientationTransportChartCoordinateMap_apply]
    have hshape : ∀ s y, P' (WithLp.toLp 2 (s, y)) =
        s • (a⁻¹ • GKEK.Mγ γ n) + E' y := by
      intro s y
      rw [hP', hP]
      rfl
    have hEorient : ekFrameDeterminant hd0 n E' = 1 := by
      rw [orientationTransportFrameDeterminant_comp, hneg, hFdet]
      norm_num
    have hEorth' : ∀ y, inner ℝ n (E' y) = 0 := by
      intro y
      rw [hE']
      exact hE (F y)
    have hPorient := orientationTransportChartDeterminantEqFrame hd0 γ hγ n E' P' a
      hn hnp hEorth' ha hshape
    refine ⟨F, E', P', hE', hP', hframeSign, hchart, Or.inr hFformula,
      hEorient, ?_⟩
    simpa [hEorient] using hPorient

/-- The reduction of an orientation-free diffusive chart to an oriented one: choose one
orientation-corrected chart and transport its bridge, profiles, geometric quantities, and defect
integrals without changing the frozen saddle data. -/
theorem orientationTransport {d : ℕ} (hd0 : 0 < d)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (γ : ℝ) (hγ : 0 < γ)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs a rs : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hUlip : LocallyLipschitz U)
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I)
    (hPlacement :
      let N := (fun c => z + P c) '' chartPairSet (I.1 ×ˢ I.2)
      Disjoint (A ∪ B) (closure N) ∧ ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs) :
    let N := (fun c => z + P c) '' chartPairSet (I.1 ×ˢ I.2)
    let r₀ : ℝ := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS
    ∃ F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (2 * d - 1)),
    ∃ E' : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
    ∃ P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
    ∃ I' : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))),
    ∃ g' : ℝ → ℝ,
    ∃ G' : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ,
    ∃ R' : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ,
    ∃ modulus' δ' : ℝ → ℝ,
      (∀ y, E' y = E (F y)) ∧
      (∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y))) ∧
      I' = (I.1, F.symm '' I.2) ∧
      (ekFrameDeterminant hd0 n E = 1 ∨ ekFrameDeterminant hd0 n E = -1) ∧
      ekChartDeterminant hd0 P = ekFrameDeterminant hd0 n E ∧
      ((∀ y, F y = y) ∨ ∀ y, F y = y -
        ((2 : ℝ) * inner ℝ y
          (EuclideanSpace.single (⟨0, by omega⟩ : Fin (2 * d - 1)) (1 : ℝ))) •
          EuclideanSpace.single (⟨0, by omega⟩ : Fin (2 * d - 1)) (1 : ℝ)) ∧
      ekFrameDeterminant hd0 n E' = 1 ∧ ekChartDeterminant hd0 P' = 1 ∧
      0 < γ * ‖n.p‖ ^ 2 ∧
      g' = GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS ∧
      (∀ y, G' y = GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS (F y)) ∧
      (∀ s y, R' s y = GKEK.Internal.Diffusive.selectedSaddleRemainder hS s (F y)) ∧
      modulus' = GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS ∧
      δ' = GKEK.Internal.Diffusive.selectedSaddleDefectScale hS ∧
      GKEK.Internal.Diffusive.DiffusiveProfileSource hd U γ qa qb z n E' P' Hs a rs
        r₀ I' g' G' modulus' ∧
      GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E' P' Hs a rs
        r₀ I' g' G' modulus' ∧
      (∀ s y, R' s y = GKEK.ham U (z + P' (WithLp.toLp 2 (s, y))) - (Hs - g' s + G' y)) ∧
      GKEK.Internal.Diffusive.saddleDefectSpec (U := U) (z := z) (P := P')
        (Hs := Hs) (I := I') δ' g' G' ∧
      (fun c => z + P' c) '' chartPairSet (I'.1 ×ˢ I'.2) = N ∧
      (∀ s : ℝ, (fun c => z + P' c) '' chartPairSet ({s} ×ˢ closure I'.2) =
        (fun c => z + P c) '' chartPairSet ({s} ×ˢ closure I.2)) ∧
      (∀ xa xb : GKEK.Phase d, ∀ φ₀ : ℝ → ℝ,
        ekSideSets U z n xa xb Hs rs N φ₀ =
          ekSideSets U z n xa xb Hs rs
            ((fun c => z + P' c) '' chartPairSet (I'.1 ×ˢ I'.2)) φ₀) ∧
      Disjoint (A ∪ B)
        (closure ((fun c => z + P' c) '' chartPairSet (I'.1 ×ˢ I'.2))) ∧
      (∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs) ∧
      GKEK.IsTerminal U lam qa A ∧ GKEK.IsTerminal U lam qb B ∧
      (∀ x y : GKEK.Phase d, ekChartMetric P' x y = ekChartMetric P x y) ∧
      ∀ ε > 0,
        GKEK.Raw.distP U P'.symm A B ε = GKEK.Raw.distP U P.symm A B ε ∧
        GKEK.cutP hd U P' A B ε = GKEK.cutP hd U P A B ε ∧
        GKEK.capDiff hd U P' Hs a A B ε = GKEK.capDiff hd U P Hs a A B ε ∧
      (∀ ε > 0,
        GKEK.Internal.Diffusive.transverseProfileIntegral G' I'.2 ε =
          GKEK.Internal.Diffusive.transverseProfileIntegral
            (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS) I.2 ε) ∧
      ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
        0 < ε ∧ 2 * δ' ε < r₀ ∧
        Integrable
          (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
            Real.exp (-(G' c.2 + R' c.1 c.2) / ε) *
              |deriv (fun s => R' s c.2) c.1|)
          (volume.restrict ({s | g' s < 2 * δ' ε} ×ˢ I'.2)) ∧
        Integrable
          (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
            Real.exp (-(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS c.2 +
              GKEK.Internal.Diffusive.selectedSaddleRemainder hS c.1 c.2) / ε) *
              |deriv (fun s => GKEK.Internal.Diffusive.selectedSaddleRemainder hS s c.2)
                c.1|)
          (volume.restrict
            ({s | GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS s <
              2 * δ' ε} ×ˢ I.2)) ∧
        (∫ c in ({s | g' s < 2 * δ' ε} ×ˢ I'.2),
          Real.exp (-(G' c.2 + R' c.1 c.2) / ε) * |deriv (fun s => R' s c.2) c.1|
            ∂volume) =
        ∫ c in ({s | GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS s <
            2 * δ' ε} ×ˢ I.2),
          Real.exp (-(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS c.2 +
            GKEK.Internal.Diffusive.selectedSaddleRemainder hS c.1 c.2) / ε) *
            |deriv (fun s => GKEK.Internal.Diffusive.selectedSaddleRemainder hS s c.2)
              c.1| ∂volume := by
  classical
  have _ := hlevel
  rcases hS.chart with ⟨hn, hnp, hEorth, ha, hP⟩
  obtain ⟨F, E', P', hE', hP', hframeSign, hchart, hFcase, hEorient, hPorient⟩ :=
    orientationTransportOrientedChart hd0 γ hγ n E P a hn hnp hEorth ha hP
  let I' : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    (I.1, F.symm '' I.2)
  let g' : ℝ → ℝ := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS
  let G' : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS (F y)
  let R' : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun s y => GKEK.Internal.Diffusive.selectedSaddleRemainder hS s (F y)
  let modulus' : ℝ → ℝ := GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS
  let δ' : ℝ → ℝ := GKEK.Internal.Diffusive.selectedSaddleDefectScale hS
  let r₀ : ℝ := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS
  let N : Set (GKEK.Phase d) := (fun c => z + P c) '' chartPairSet (I.1 ×ˢ I.2)
  have hI' : I' = (I.1, F.symm '' I.2) := rfl
  have hOriented := orientationTransportProfileGeometrySources hS F E' P' I'
    hE' hP' hI'
  rcases hOriented with ⟨hProfileSource, hGeometrySource⟩
  have hBridge := orientationTransportBridgeImage z F P P' I I' hP' hI'
  have hFrameChart : ekChartDeterminant hd0 P = ekFrameDeterminant hd0 n E := hchart
  have haPos : 0 < γ * ‖n.p‖ ^ 2 := by
    have hnormp : 0 < ‖n.p‖ := norm_pos_iff.mpr hnp
    positivity
  have hRformula : ∀ s y,
      R' s y = GKEK.ham U (z + P' (WithLp.toLp 2 (s, y))) - (Hs - g' s + G' y) := by
    intro s y
    simp [R', g', G', GKEK.Internal.Diffusive.selectedSaddleRemainder, hP']
  have hSpec : GKEK.Internal.Diffusive.saddleDefectSpec
      (U := U) (z := z) (P := P') (Hs := Hs) (I := I') δ' g' G' := by
    exact orientationTransportDefectSpec hS F P' I' hP' hI'
  have hEnd : ∀ s : ℝ,
      (fun c => z + P' c) '' chartPairSet ({s} ×ˢ closure I'.2) =
        (fun c => z + P c) '' chartPairSet ({s} ×ˢ closure I.2) := by
    intro s
    have hI2 : I'.2 = F.symm '' I.2 := congrArg Prod.snd hI'
    rw [hI2]
    exact orientationTransportEndFace z F P P' I.2 s hP'
  have hSide : ∀ xa xb : GKEK.Phase d, ∀ φ₀ : ℝ → ℝ,
      ekSideSets U z n xa xb Hs rs N φ₀ =
        ekSideSets U z n xa xb Hs rs
          ((fun c => z + P' c) '' chartPairSet (I'.1 ×ˢ I'.2)) φ₀ := by
    intro xa xb φ₀
    rw [hBridge]
  have hMetric := orientationTransportChartMetric F P P' hP'
  let Q := orientationTransportChartCoordinateIsometry F
  have hP'eq : P' = Q.toContinuousLinearEquiv.trans P := by
    ext c
    let s := (WithLp.ofLp c).1
    let y := (WithLp.ofLp c).2
    have hc : c = WithLp.toLp 2 (s, y) := by
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext rfl rfl
    rw [hc]
    rw [hP']
    change P (WithLp.toLp 2 (s, F y)) = P (Q (WithLp.toLp 2 (s, y)))
    rw [orientationTransportChartCoordinateIsometry_apply]
  have hCap : ∀ ε > 0,
      GKEK.Raw.distP U P'.symm A B ε = GKEK.Raw.distP U P.symm A B ε ∧
      GKEK.cutP hd U P' A B ε = GKEK.cutP hd U P A B ε ∧
      GKEK.capDiff hd U P' Hs a A B ε = GKEK.capDiff hd U P Hs a A B ε := by
    intro ε hε
    rw [hP'eq]
    refine ⟨(orientationTransportDistP U P Q A B ε).symm,
      orientationTransportCutP hd U hUlip P Q A B ε,
      orientationTransportCapDiff hd U hUlip P Q Hs a A B ε⟩
  have hTransProfile : ∀ ε > 0,
      GKEK.Internal.Diffusive.transverseProfileIntegral G' I'.2 ε =
        GKEK.Internal.Diffusive.transverseProfileIntegral
          (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS) I.2 ε := by
    intro ε hε
    have hI2 : I'.2 = F.symm '' I.2 := congrArg Prod.snd hI'
    rw [hI2]
    exact orientationTransportTransverseProfileIntegral F
      (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS) I.2 ε
  have hδtend : Tendsto δ' (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
    have hh := hSpec
    unfold GKEK.Internal.Diffusive.saddleDefectSpec at hh
    exact hh.2.2.1
  have hδpos : ∀ ε > 0, 0 < δ' ε := by
    have hh := hSpec
    unfold GKEK.Internal.Diffusive.saddleDefectSpec at hh
    exact hh.1
  have hr₀pos : 0 < r₀ := hProfileSource.profiles1.1
  have hsmallEvent : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 2 * δ' ε < r₀ := by
    have hevent : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), δ' ε < r₀ / 2 :=
      hδtend.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hevent] with ε hε
    linarith
  have hOldProf1 : 0 < r₀ ∧ ConvexOn ℝ univ g' ∧
      ConvexOn ℝ univ (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS) ∧
      ∀ s, 0 ≤ g' s := by
    simpa [r₀, g'] using GKEK.Internal.Diffusive.selectedSaddleProfileAssumptions hS
  have hOldProf4 :
      (∀ y, 0 ≤ GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS y) ∧
      g' 0 = 0 ∧
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS 0 = 0 ∧
      Bornology.IsBounded {s | g' s < r₀} := by
    simpa [r₀, g'] using GKEK.Internal.Diffusive.selectedSaddleProfileTail4 hS
  have hOldProf8 :
      Bornology.IsBounded {y | GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS y < r₀} := by
    rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail8 hS with
      ⟨hGBoundedRaw, _, _, _⟩
    rw [← encTransChooseEq hS, ← encRadiusChooseEq hS] at hGBoundedRaw
    exact hGBoundedRaw
  have hOldProfiles :
      ConvexOn ℝ univ g' ∧
      ConvexOn ℝ univ (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS) ∧
      (∀ s, 0 ≤ g' s) ∧
      (∀ y, 0 ≤ GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS y) ∧
      g' 0 = 0 ∧ GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS 0 = 0 ∧
      Bornology.IsBounded {s | g' s < r₀} ∧
      Bornology.IsBounded
        {y | GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS y < r₀} := by
    exact ⟨hOldProf1.2.1, hOldProf1.2.2.1, hOldProf1.2.2.2,
      hOldProf4.1, hOldProf4.2.1, hOldProf4.2.2.1, hOldProf4.2.2.2, hOldProf8⟩
  have hNewProfiles : ConvexOn ℝ univ g' ∧ ConvexOn ℝ univ G' ∧
      (∀ s, 0 ≤ g' s) ∧ (∀ y, 0 ≤ G' y) ∧ g' 0 = 0 ∧ G' 0 = 0 ∧
      Bornology.IsBounded {s | g' s < r₀} ∧ Bornology.IsBounded {y | G' y < r₀} := by
    rcases hProfileSource.profiles1 with ⟨_, hgconv, hGconv, hgnonneg⟩
    rcases hProfileSource.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
    exact ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero, hgbounded,
      hProfileSource.profiles3.1⟩
  have hTail16 :
      4 * rs < r₀ ∧ (∀ t ∈ Icc (0 : ℝ) (4 * rs),
        GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS t ≤ t / 8) ∧
      I = ({s | g' s < 4 * rs},
        {y | GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS y < rs}) := by
    rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail16 hS with
      ⟨h4rsRaw, hωboundRaw, hIraw, _⟩
    rw [← encRadiusChooseEq hS] at h4rsRaw
    rw [← encModulusChooseEq hS] at hωboundRaw
    rw [← encTransChooseEq hS, ← encLongChooseEq hS] at hIraw
    exact ⟨h4rsRaw, hωboundRaw, hIraw⟩
  have hOldI2 : I.2 =
      {y | GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS y < rs} :=
    congrArg Prod.snd hTail16.2.2
  have hNewI2 : I'.2 = {y | G' y < rs} :=
    congrArg Prod.snd hProfileSource.profiles5.2.2
  have hEvent : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < ε ∧ 2 * δ' ε < r₀ ∧
      Integrable
        (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          Real.exp (-(G' c.2 + R' c.1 c.2) / ε) * |deriv (fun s => R' s c.2) c.1|)
        (volume.restrict ({s | g' s < 2 * δ' ε} ×ˢ I'.2)) ∧
      Integrable
        (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          Real.exp (-(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS c.2 +
            GKEK.Internal.Diffusive.selectedSaddleRemainder hS c.1 c.2) / ε) *
            |deriv (fun s => GKEK.Internal.Diffusive.selectedSaddleRemainder hS s c.2)
              c.1|)
        (volume.restrict
          ({s | GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS s <
            2 * δ' ε} ×ˢ I.2)) ∧
      (∫ c in ({s | g' s < 2 * δ' ε} ×ˢ I'.2),
        Real.exp (-(G' c.2 + R' c.1 c.2) / ε) *
          |deriv (fun s => R' s c.2) c.1| ∂volume) =
      ∫ c in ({s | GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS s <
          2 * δ' ε} ×ˢ I.2),
        Real.exp (-(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS c.2 +
          GKEK.Internal.Diffusive.selectedSaddleRemainder hS c.1 c.2) / ε) *
          |deriv (fun s => GKEK.Internal.Diffusive.selectedSaddleRemainder hS s c.2)
            c.1| ∂volume := by
    have heps : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε := self_mem_nhdsWithin
    filter_upwards [heps, hsmallEvent] with ε hε hsmall
    have hintOld := orientationTransportOldDefectIntegrableAt U hUlip z P Hs r₀ rs g'
      (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS) (δ' ε) ε hOldProfiles
      (hOldProf1.1) ⟨hProfileSource.profiles4.2.2.2, hTail16.1⟩
      (hδpos ε hε) hsmall hε
    have hintNew := orientationTransportOldDefectIntegrableAt U hUlip z P' Hs r₀ rs g' G'
      (δ' ε) ε hNewProfiles hProfileSource.profiles1.1
      ⟨hProfileSource.profiles4.2.2.2, hProfileSource.profiles5.1⟩
      (hδpos ε hε) hsmall hε
    have hEqInt :
        (∫ c in ({s | g' s < 2 * δ' ε} ×ˢ I'.2),
          Real.exp (-(G' c.2 + R' c.1 c.2) / ε) *
            |deriv (fun s => R' s c.2) c.1| ∂volume) =
        ∫ c in ({s | g' s < 2 * δ' ε} ×ˢ I.2),
          Real.exp (-(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS c.2 +
            GKEK.Internal.Diffusive.selectedSaddleRemainder hS c.1 c.2) / ε) *
            |deriv (fun s => GKEK.Internal.Diffusive.selectedSaddleRemainder hS s c.2)
              c.1| ∂volume := by
      rw [show I'.2 = F.symm '' I.2 from congrArg Prod.snd hI']
      simpa [G', R', g', GKEK.Internal.Diffusive.selectedSaddleRemainder] using
        orientationTransportPairSetIntegral F {s | g' s < 2 * δ' ε} I.2
          (fun c => Real.exp (-(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS c.2 +
            GKEK.Internal.Diffusive.selectedSaddleRemainder hS c.1 c.2) / ε) *
            |deriv (fun s => GKEK.Internal.Diffusive.selectedSaddleRemainder hS s c.2)
              c.1|)
    refine ⟨hε, hsmall, ?_, ?_, ?_⟩
    · rw [hNewI2]
      simpa [hP', g', G', R', hRformula,
        GKEK.Internal.Diffusive.selectedSaddleRemainder] using hintNew
    · rw [hOldI2]
      simpa [g', GKEK.Internal.Diffusive.selectedSaddleRemainder] using hintOld
    · simpa [g'] using hEqInt
  have hPlacement' : Disjoint (A ∪ B) (closure N) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs := by
    simpa [N] using hPlacement
  refine ⟨F, E', P', I', g', G', R', modulus', δ', ?_⟩
  refine ⟨hE', hP', hI', hframeSign, hFrameChart, hFcase, hEorient, hPorient,
    haPos, rfl, ?_, ?_, rfl, rfl, hProfileSource, hGeometrySource, hRformula,
    hSpec, hBridge, hEnd, ?_, ?_, ?_, hA, hB, hMetric, ?_⟩
  · intro y
    rfl
  · intro s y
    rfl
  · exact hSide
  · rw [hBridge]
    exact hPlacement'.1
  · exact hPlacement'.2
  · intro ε hε
    obtain ⟨hDist, hCut, hCapacity⟩ := hCap ε hε
    exact ⟨hDist, hCut, hCapacity, hTransProfile, hEvent⟩

end GKEK.Internal.Assembly

end
