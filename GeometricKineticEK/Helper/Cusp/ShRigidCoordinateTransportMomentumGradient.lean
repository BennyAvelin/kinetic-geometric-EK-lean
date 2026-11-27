/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Rigid transport of weak momentum gradients

The momentum gradient step in the proof of the transport of the cusp equations under rigid changes
of coordinates, sourced. -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cusp

private noncomputable def cuspRigidPhaseLinear (d : ℕ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) :
    Phase d ≃ₗᵢ[ℝ] Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 O O

private noncomputable def cuspRigidPhaseShift (d : ℕ) (q₀ : Pos d) : Phase d :=
  Phase.mk q₀ 0

private noncomputable def cuspRigidPhaseMap {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Phase d → Phase d :=
  fun x => cuspRigidPhaseLinear d O (x - cuspRigidPhaseShift d q₀)

private noncomputable def cuspRigidPhaseMapInv {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Phase d → Phase d :=
  fun x => (cuspRigidPhaseLinear d O).symm x + cuspRigidPhaseShift d q₀

private theorem cuspRigidPhaseMap_apply {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (x : Phase d) :
    cuspRigidPhaseMap O q₀ x = Phase.mk (O (x.q - q₀)) (O x.p) := by
  simp [cuspRigidPhaseMap, cuspRigidPhaseLinear, cuspRigidPhaseShift, Phase.mk,
    Phase.q, Phase.p, LinearIsometryEquiv.withLpProdCongr_apply]

private theorem cuspRigidPhaseMapInv_apply {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (x : Phase d) :
    cuspRigidPhaseMapInv O q₀ x = Phase.mk (O.symm x.q + q₀) (O.symm x.p) := by
  simp only [cuspRigidPhaseMapInv, cuspRigidPhaseLinear, cuspRigidPhaseShift,
    Phase.mk, Phase.q, Phase.p]
  rw [← WithLp.toLp_add]
  apply congrArg (WithLp.toLp (2 : ℝ≥0∞))
  ext <;> simp

private theorem cuspRigidPhaseMap_leftInv {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (x : Phase d) :
    cuspRigidPhaseMapInv O q₀ (cuspRigidPhaseMap O q₀ x) = x := by
  rw [cuspRigidPhaseMapInv_apply, cuspRigidPhaseMap_apply]
  rw [← WithLp.toLp_ofLp (2 : ℝ≥0∞) x]
  apply congrArg (WithLp.toLp (2 : ℝ≥0∞))
  ext <;> simp [Phase.mk, Phase.q, Phase.p]

private theorem cuspRigidPhaseMap_rightInv {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (x : Phase d) :
    cuspRigidPhaseMap O q₀ (cuspRigidPhaseMapInv O q₀ x) = x := by
  rw [cuspRigidPhaseMap_apply, cuspRigidPhaseMapInv_apply]
  rw [← WithLp.toLp_ofLp (2 : ℝ≥0∞) x]
  apply congrArg (WithLp.toLp (2 : ℝ≥0∞))
  ext <;> simp [Phase.mk, Phase.q, Phase.p]

private theorem cuspRigidPhaseMap_measurePreserving {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    MeasurePreserving (cuspRigidPhaseMap O q₀) (volume : Measure (Phase d)) volume := by
  have hcoords : MeasurePreserving (WithLp.ofLp : Phase d → Pos d × Pos d)
      volume (volume.prod volume) := WithLp.volume_preserving_ofLp (Pos d) (Pos d)
  have hq : MeasurePreserving (fun q : Pos d => O (q - q₀)) volume volume := by
    have hsub := (volume : Measure (Pos d)).measurePreserving_sub_left q₀
    have hneg := LinearIsometryEquiv.measurePreserving
      (LinearIsometryEquiv.neg ℝ : Pos d ≃ₗᵢ[ℝ] Pos d)
    have hshift := hneg.comp hsub
    have h := (LinearIsometryEquiv.measurePreserving O).comp hshift
    convert h using 1
    funext q
    simp [sub_eq_add_neg]
  have hp := LinearIsometryEquiv.measurePreserving O
  have hprod : MeasurePreserving
      (fun x : Pos d × Pos d => (O (x.1 - q₀), O x.2))
      (volume.prod volume) (volume.prod volume) := by
    convert hq.prod hp using 1
    funext x
    rfl
  have h := (WithLp.volume_preserving_toLp (Pos d) (Pos d)).comp
    (hprod.comp hcoords)
  convert h using 1
  funext x
  rw [cuspRigidPhaseMap_apply]
  rfl

private theorem cuspRigidPhaseMap_continuous {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Continuous (cuspRigidPhaseMap O q₀) := by
  change Continuous (fun x => cuspRigidPhaseLinear d O (x - cuspRigidPhaseShift d q₀))
  exact (cuspRigidPhaseLinear d O).continuous.comp
    (continuous_id.sub continuous_const)

private theorem cuspRigidPhaseMapInv_continuous {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Continuous (cuspRigidPhaseMapInv O q₀) := by
  change Continuous (fun x => (cuspRigidPhaseLinear d O).symm x + cuspRigidPhaseShift d q₀)
  exact ((cuspRigidPhaseLinear d O).symm.continuous.comp continuous_id).add continuous_const

private theorem cuspRigidPhaseMap_contDiff {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ContDiff ℝ ∞ (cuspRigidPhaseMap O q₀) := by
  change ContDiff ℝ ∞ (fun x => cuspRigidPhaseLinear d O (x - cuspRigidPhaseShift d q₀))
  exact (cuspRigidPhaseLinear d O).contDiff.comp (contDiff_id.sub contDiff_const)

private theorem cuspRigidPhaseMapInv_contDiff {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ContDiff ℝ ∞ (cuspRigidPhaseMapInv O q₀) := by
  change ContDiff ℝ ∞
    (fun x => (cuspRigidPhaseLinear d O).symm x + cuspRigidPhaseShift d q₀)
  exact (cuspRigidPhaseLinear d O).symm.contDiff.add contDiff_const

private noncomputable def cuspRigidPhaseHomeomorph {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) : Phase d ≃ₜ Phase d :=
  Homeomorph.mk
    { toFun := cuspRigidPhaseMap O q₀
      invFun := cuspRigidPhaseMapInv O q₀
      left_inv := cuspRigidPhaseMap_leftInv O q₀
      right_inv := cuspRigidPhaseMap_rightInv O q₀ }
    (cuspRigidPhaseMap_continuous O q₀)
    (cuspRigidPhaseMapInv_continuous O q₀)

private theorem cuspRigidPhaseTest_comp {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.IsPhaseTest (fun x => φ (cuspRigidPhaseMap O q₀ x)) := by
  constructor
  · exact hφ.1.comp (cuspRigidPhaseMap_contDiff O q₀)
  · exact hφ.2.comp_homeomorph (cuspRigidPhaseHomeomorph O q₀)

private theorem cuspRigidPhaseTest_support {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (Phase d))
    (φ : Phase d → ℝ) (hsupp : tsupport φ ⊆ cuspRigidPhaseMap O q₀ '' D) :
    tsupport (fun x => φ (cuspRigidPhaseMap O q₀ x)) ⊆ D := by
  have hfun : (fun x => φ (cuspRigidPhaseMap O q₀ x)) =
      φ ∘ cuspRigidPhaseHomeomorph O q₀ := rfl
  rw [hfun, tsupport_comp_eq_preimage φ (cuspRigidPhaseHomeomorph O q₀)]
  intro x hx
  rcases hsupp hx with ⟨y, hy, heq⟩
  have hxy : y = x := by
    calc
      y = cuspRigidPhaseMapInv O q₀ (cuspRigidPhaseMap O q₀ y) := by
        rw [cuspRigidPhaseMap_leftInv]
      _ = cuspRigidPhaseMapInv O q₀ (cuspRigidPhaseMap O q₀ x) := congrArg _ heq
      _ = x := cuspRigidPhaseMap_leftInv O q₀ x
  exact hxy ▸ hy

private theorem cuspRigidPhaseMapLocallyMemLp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (Phase d))
    (f : Phase d → E) (hf : GKEK.LocallyMemLpOn volume D f) :
    GKEK.LocallyMemLpOn volume (cuspRigidPhaseMap O q₀ '' D)
      (fun x => f (cuspRigidPhaseMapInv O q₀ x)) := by
  intro K hK hKD
  let H := cuspRigidPhaseHomeomorph O q₀
  let Kpre := cuspRigidPhaseMapInv O q₀ '' K
  have hKpre : IsCompact Kpre := hK.image (cuspRigidPhaseMapInv_continuous O q₀)
  have hKpreD : Kpre ⊆ D := by
    rintro x ⟨y, hy, rfl⟩
    rcases hKD hy with ⟨z, hz, heq⟩
    have : cuspRigidPhaseMapInv O q₀ y = z := by
      rw [← heq]
      exact cuspRigidPhaseMap_leftInv O q₀ z
    exact this ▸ hz
  have hmem := hf Kpre hKpre hKpreD
  have hKimage : cuspRigidPhaseMap O q₀ '' Kpre = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨z, hz, rfl⟩
      simpa only [cuspRigidPhaseMap_rightInv] using hz
    · intro hx
      exact ⟨cuspRigidPhaseMapInv O q₀ x, ⟨x, hx, rfl⟩,
        cuspRigidPhaseMap_rightInv O q₀ x⟩
  have hpres := (cuspRigidPhaseMap_measurePreserving O q₀).restrict_image_emb
    H.measurableEmbedding Kpre
  have hpres' : MeasurePreserving (cuspRigidPhaseMap O q₀)
      (volume.restrict Kpre) (volume.restrict K) := by
    simpa only [hKimage] using hpres
  have hpresInv := MeasurePreserving.symm H.toMeasurableEquiv
    (cuspRigidPhaseMap_measurePreserving O q₀)
  have hpresInv' : MeasurePreserving (cuspRigidPhaseMapInv O q₀)
      (volume.restrict K) (volume.restrict Kpre) := by
    have h := hpresInv.restrict_image_emb H.symm.measurableEmbedding K
    convert h using 1
    · rfl
    · rfl
  have hcomp := hmem.comp_measurePreserving hpresInv'
  have hfun : (fun x => f (cuspRigidPhaseMapInv O q₀ x)) = f ∘ H.symm := by
    funext x
    rfl
  simpa only [Function.comp_def, hfun] using hcomp

private theorem cuspRigidPhaseMapLocallyIntegrable {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (Phase d))
    (hD : IsOpen D) (f : Phase d → E)
    (hf : LocallyIntegrableOn f D volume) :
    LocallyIntegrableOn (fun x => f (cuspRigidPhaseMapInv O q₀ x))
      (cuspRigidPhaseMap O q₀ '' D) volume := by
  have hD' : IsOpen (cuspRigidPhaseMap O q₀ '' D) :=
    (cuspRigidPhaseHomeomorph O q₀).isOpenMap D hD
  rw [locallyIntegrableOn_iff hD'.isLocallyClosed]
  intro K hKD hK
  let Kpre := cuspRigidPhaseMapInv O q₀ '' K
  have hKpre : IsCompact Kpre := hK.image (cuspRigidPhaseMapInv_continuous O q₀)
  have hKpreD : Kpre ⊆ D := by
    rintro x ⟨y, hy, rfl⟩
    rcases hKD hy with ⟨z, hz, heq⟩
    rw [← heq, cuspRigidPhaseMap_leftInv]
    exact hz
  have hmem : IntegrableOn f Kpre volume := hf.integrableOn_compact_subset hKpreD hKpre
  have hpresInv := MeasurePreserving.symm (cuspRigidPhaseHomeomorph O q₀).toMeasurableEquiv
    (cuspRigidPhaseMap_measurePreserving O q₀)
  have hpresInv' : MeasurePreserving (cuspRigidPhaseMapInv O q₀)
      (volume.restrict K) (volume.restrict Kpre) := by
    have h := hpresInv.restrict_image_emb
      (cuspRigidPhaseHomeomorph O q₀).symm.measurableEmbedding K
    convert h using 1 <;> rfl
  have hmemRestr : Integrable f (volume.restrict Kpre) := by
    simpa only [IntegrableOn] using hmem
  have hmem' : Integrable (f ∘ cuspRigidPhaseMapInv O q₀) (volume.restrict K) :=
    hpresInv'.integrable_comp_of_integrable hmemRestr
  convert hmem' using 1
  rfl

private noncomputable def cuspMomentumEmbedCLM {d : ℕ} : Pos d →L[ℝ] Phase d :=
  (WithLp.prodContinuousLinearEquiv (2 : ℝ≥0∞) ℝ (Pos d) (Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))

private theorem cuspMomentumEmbedL_apply {d : ℕ} (p : Pos d) :
    cuspMomentumEmbedCLM p = Phase.mk 0 p := by
  simp [cuspMomentumEmbedCLM, Phase.mk, WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem cuspPhaseMomentumSlice_hasFDeriv {d : ℕ} (q p : Pos d) :
    HasFDerivAt (fun y : Pos d => Phase.mk q y) cuspMomentumEmbedCLM p := by
  have h := cuspMomentumEmbedCLM.hasFDerivAt (x := p)
  convert h.add_const (Phase.mk q 0) using 1
  funext y
  rw [cuspMomentumEmbedL_apply]
  simp only [Phase.mk]
  change WithLp.toLp 2 (q, y) = WithLp.toLp 2 (0, y) + WithLp.toLp 2 (q, 0)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private theorem cuspPhaseMomentumPartial_eq_fderiv {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let E : Pos d →L[ℝ] Phase d := cuspMomentumEmbedCLM
  have hE := cuspPhaseMomentumSlice_hasFDeriv x.q x.p
  have hpoint : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
  have hφx : DifferentiableAt ℝ φ (Phase.mk x.q x.p) := by
    simpa only [hpoint] using hφ.differentiable (by simp) x
  have hcomp := hφx.hasFDerivAt.comp x.p hE
  have hderiv := hcomp.fderiv
  calc
    GKEK.phaseMomentumPartial φ i x =
        fderiv ℝ (fun p : Pos d => φ (Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ φ (Phase.mk x.q x.p)
          (Phase.mk 0 (EuclideanSpace.single i 1)) := by
      change (fderiv ℝ (φ ∘ (fun p : Pos d => Phase.mk x.q p)) x.p)
        (EuclideanSpace.single i 1) = _
      rw [hderiv]
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
    _ = fderiv ℝ φ x (Phase.mk 0 (EuclideanSpace.single i 1)) := by rw [hpoint]

private theorem cuspPhaseMomentumPartial_rigidPullback {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (φ : Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    fderiv ℝ (fun p : Pos d => φ (cuspRigidPhaseMap O q₀ (Phase.mk x.q p))) x.p
        (O.symm (EuclideanSpace.single i 1)) =
      GKEK.phaseMomentumPartial φ i (cuspRigidPhaseMap O q₀ x) := by
  let qPrime := O (x.q - q₀)
  let g : Pos d → ℝ := fun p => φ (Phase.mk qPrime p)
  have hslice : (fun p : Pos d => φ (cuspRigidPhaseMap O q₀ (Phase.mk x.q p))) =
      g ∘ O := by
    funext p
    simp [g, qPrime, cuspRigidPhaseMap_apply, Phase.mk, Phase.q, Phase.p]
  have hEmbed : DifferentiableAt ℝ (fun p : Pos d => Phase.mk qPrime p) (O x.p) :=
    (cuspPhaseMomentumSlice_hasFDeriv qPrime (O x.p)).differentiableAt
  have hφy : DifferentiableAt ℝ φ (Phase.mk qPrime (O x.p)) :=
    hφ.differentiable (by simp) (Phase.mk qPrime (O x.p))
  have hg : DifferentiableAt ℝ g (O x.p) := by
    exact DifferentiableAt.comp (O x.p) hφy hEmbed
  have hO : DifferentiableAt ℝ (O : Pos d → Pos d) x.p := by
    exact O.toLinearIsometry.toContinuousLinearMap.differentiableAt
  have hOder := O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt (x := x.p)
  have hOder' : fderiv ℝ (O : Pos d → Pos d) x.p =
      O.toLinearIsometry.toContinuousLinearMap := by
    change fderiv ℝ O.toLinearIsometry.toContinuousLinearMap x.p = _
    exact hOder.fderiv
  have hchain : fderiv ℝ (g ∘ O) x.p =
      (fderiv ℝ g (O x.p)).comp O.toLinearIsometry.toContinuousLinearMap := by
    rw [fderiv_comp (f := O) (g := g) (x := x.p) hg hO, hOder']
  rw [hslice, hchain]
  change (fderiv ℝ g (O x.p))
      (O.toLinearIsometry.toContinuousLinearMap (O.symm (EuclideanSpace.single i 1))) = _
  rw [show O.toLinearIsometry.toContinuousLinearMap (O.symm (EuclideanSpace.single i 1)) =
      EuclideanSpace.single i 1 by simp]
  rw [cuspRigidPhaseMap_apply]
  rfl

private theorem cuspPhaseMomentumPartial_continuous {d : ℕ} (φ : Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    Continuous (fun x => GKEK.phaseMomentumPartial φ i x) := by
  have h := hφ.1.continuous_fderiv_apply (by simp)
  have hcomp : Continuous (fun x : Phase d =>
      (fderiv ℝ φ x) (Phase.mk 0 (EuclideanSpace.single i 1))) := by
    exact h.comp (continuous_id.prodMk continuous_const)
  convert hcomp using 1
  funext x
  exact cuspPhaseMomentumPartial_eq_fderiv φ hφ.1 i x

private theorem cuspPhaseMomentumPartial_hasCompactSupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    HasCompactSupport (fun x => GKEK.phaseMomentumPartial φ i x) := by
  have hEq : (fun x => GKEK.phaseMomentumPartial φ i x) =
      fun x => fderiv ℝ φ x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext x
    exact cuspPhaseMomentumPartial_eq_fderiv φ hφ.1 i x
  rw [hEq]
  exact hφ.2.fderiv_apply ℝ (Phase.mk 0 (EuclideanSpace.single i 1))

private theorem cuspPhaseMomentumPartial_tsupport_subset {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    tsupport (fun x => GKEK.phaseMomentumPartial φ i x) ⊆ tsupport φ := by
  have hEq : (fun x => GKEK.phaseMomentumPartial φ i x) =
      fun x => fderiv ℝ φ x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext x
    exact cuspPhaseMomentumPartial_eq_fderiv φ hφ.1 i x
  rw [hEq]
  exact tsupport_fderiv_apply_subset ℝ _

private theorem cuspIntegrableOn_mul_compactTest {d : ℕ} (D : Set (Phase d))
    (hD : IsOpen D) (f g : Phase d → ℝ)
    (hf : LocallyIntegrableOn f D volume) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ D) :
    IntegrableOn (fun x => f x * g x) D volume := by
  let K := tsupport g
  have hK : IsCompact K := hgc
  have hKD : K ⊆ D := hgs
  have hbase : IntegrableOn f K volume := hf.integrableOn_compact_subset hKD hK
  have hprodK : IntegrableOn (fun x => f x * g x) K volume :=
    hbase.mul_continuousOn hg.continuousOn hK
  have hprodSupport : Function.support (fun x => f x * g x) ⊆ K := by
    exact (subset_tsupport _).trans (tsupport_mul_subset_right.trans (by rfl))
  have hprodD : IntegrableOn (fun x => f x * g x)
      (D ∩ Function.support (fun x => f x * g x)) volume :=
    hprodK.mono_set (inter_subset_right.trans hprodSupport)
  exact IntegrableOn.of_inter_support hD.measurableSet hprodD

private theorem cuspPhaseMomentumDirectionalIBP {d : ℕ} (D : Set (Phase d))
    (hD : IsOpen D) (u : Phase d → ℝ) (G : Phase d → Pos d)
    (hu : LocallyIntegrableOn u D volume) (hG : LocallyIntegrableOn G D volume)
    (hIBP : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → ∀ i,
      ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        -∫ x in D, G x i * φ x ∂volume)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (hsupp : tsupport φ ⊆ D)
    (v : Pos d) :
    ∫ x in D, u x *
        fderiv ℝ (fun p : Pos d => φ (Phase.mk x.q p)) x.p v ∂volume =
      -∫ x in D, inner ℝ (G x) v * φ x ∂volume := by
  let s : Finset (Fin d) := Finset.univ
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v |>.symm
  have hderiv (x : Phase d) :
      fderiv ℝ (fun p : Pos d => φ (Phase.mk x.q p)) x.p v =
        ∑ i : Fin d, v i * GKEK.phaseMomentumPartial φ i x := by
    calc
      fderiv ℝ (fun p : Pos d => φ (Phase.mk x.q p)) x.p v =
          fderiv ℝ (fun p : Pos d => φ (Phase.mk x.q p)) x.p
            (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) :=
        congrArg _ hv
      _ = ∑ i : Fin d, v i * GKEK.phaseMomentumPartial φ i x := by
        rw [map_sum]
        simp [GKEK.phaseMomentumPartial, smul_eq_mul]
  have hinner (x : Phase d) :
      inner ℝ (G x) v = ∑ i : Fin d, v i * G x i := by
    simp [PiLp.inner_apply]
  have hleft : ∀ i ∈ s,
      IntegrableOn (fun x => v i * (u x * GKEK.phaseMomentumPartial φ i x)) D volume := by
    intro i hi
    apply (cuspIntegrableOn_mul_compactTest D hD u
      (fun x => GKEK.phaseMomentumPartial φ i x) hu
      (cuspPhaseMomentumPartial_continuous φ hφ i)
      (cuspPhaseMomentumPartial_hasCompactSupport φ hφ i)
      ((cuspPhaseMomentumPartial_tsupport_subset φ hφ i).trans hsupp)).const_mul
  have hGcomp (i : Fin d) : LocallyIntegrableOn (fun x => G x i) D volume := by
    let L : Pos d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have h := L.locallyIntegrableOn_comp hG
    have hEq : L ∘ G = fun x => G x i := by
      funext x
      change (EuclideanSpace.proj (𝕜 := ℝ) i) (G x) = (G x).ofLp i
      rfl
    rw [← hEq]
    exact h
  have hright : ∀ i ∈ s,
      IntegrableOn (fun x => v i * (G x i * φ x)) D volume := by
    intro i hi
    apply (cuspIntegrableOn_mul_compactTest D hD (fun x => G x i) φ (hGcomp i)
      hφ.1.continuous hφ.2 hsupp).const_mul
  rw [show (fun x => u x *
      fderiv ℝ (fun p : Pos d => φ (Phase.mk x.q p)) x.p v) =
        fun x => ∑ i ∈ s, v i * (u x * GKEK.phaseMomentumPartial φ i x) by
    funext x
    rw [hderiv]
    simp [s, Finset.mul_sum, mul_assoc, mul_comm]]
  rw [integral_finsetSum s hleft]
  rw [show (fun x => inner ℝ (G x) v * φ x) =
      fun x => ∑ i ∈ s, v i * (G x i * φ x) by
    funext x
    rw [hinner]
    simp [s, Finset.mul_sum, mul_left_comm, mul_comm]]
  rw [integral_finsetSum s hright]
  simp_rw [integral_const_mul]
  have hterms : ∀ i ∈ s,
      v i * (∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume) =
        -(v i * ∫ x in D, G x i * φ x ∂volume) := by
    intro i hi
    rw [hIBP φ hφ hsupp i]
    ring
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact hterms i hi

private theorem cuspRigidPhaseCuspWeakTransport {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (Phase d))
    (hD : IsOpen D) (u : Phase d → ℝ) (G : Phase d → Pos d)
    (hWeak : CuspWeakMomentumGradientOn D u G) :
    CuspWeakMomentumGradientOn (cuspRigidPhaseMap O q₀ '' D)
      (fun x => u (cuspRigidPhaseMapInv O q₀ x))
      (fun x => O (G (cuspRigidPhaseMapInv O q₀ x))) := by
  rcases hWeak with ⟨-, hu, hG, hIBP⟩
  let Φ := cuspRigidPhaseMap O q₀
  let Φinv := cuspRigidPhaseMapInv O q₀
  let H := cuspRigidPhaseHomeomorph O q₀
  have hDimage : IsOpen (Φ '' D) := H.isOpenMap D hD
  have hpres := cuspRigidPhaseMap_measurePreserving O q₀
  have hGimage : LocallyIntegrableOn (fun x => O (G (Φinv x))) (Φ '' D) volume := by
    have hG' := cuspRigidPhaseMapLocallyIntegrable O q₀ D hD G hG
    have hG'' := O.toLinearIsometry.toContinuousLinearMap.locallyIntegrableOn_comp hG'
    have hEq : (fun x => O (G (Φinv x))) =
        O.toLinearIsometry.toContinuousLinearMap ∘ fun x => G (Φinv x) := by
      funext x
      rfl
    rw [hEq]
    exact hG''
  refine ⟨hDimage,
    cuspRigidPhaseMapLocallyIntegrable O q₀ D hD u hu,
    hGimage, ?_⟩
  intro φ hφ hsupp i
  let ψ : Phase d → ℝ := fun x => φ (Φ x)
  have hψ : GKEK.IsPhaseTest ψ := cuspRigidPhaseTest_comp O q₀ φ hφ
  have hψsupp : tsupport ψ ⊆ D := cuspRigidPhaseTest_support O q₀ D φ hsupp
  let v := O.symm (EuclideanSpace.single i (1 : ℝ))
  have hdir := cuspPhaseMomentumDirectionalIBP D hD u G hu hG hIBP ψ hψ hψsupp v
  have hder (y : Phase d) :
      GKEK.phaseMomentumPartial φ i (Φ y) =
        fderiv ℝ (fun p : Pos d => ψ (Phase.mk y.q p)) y.p v := by
    simpa [ψ, Φ, v] using
      (cuspPhaseMomentumPartial_rigidPullback O q₀ φ hφ.1 i y).symm
  have hcoord (y : Phase d) :
      (O (G y)) i = inner ℝ (G y) v := by
    calc
      (O (G y)) i = inner ℝ (O (G y)) (EuclideanSpace.single i (1 : ℝ)) := by
        simpa [EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.inner_basisFun_real (ι := Fin d) (O (G y)) i).symm
      _ = inner ℝ (G y) v := by
        rw [← O.inner_map_map (G y) v]
        simp [v]
  have hleft :
      (∫ x in Φ '' D, u (Φinv x) * GKEK.phaseMomentumPartial φ i x ∂volume) =
        ∫ y in D, u y *
          fderiv ℝ (fun p : Pos d => ψ (Phase.mk y.q p)) y.p v ∂volume := by
    rw [hpres.setIntegral_image_emb H.measurableEmbedding
      (fun x => u (Φinv x) * GKEK.phaseMomentumPartial φ i x) D]
    apply setIntegral_congr_fun hD.measurableSet
    intro y hy
    dsimp only [Φinv, Φ]
    rw [cuspRigidPhaseMap_leftInv O q₀ y, hder y]
  have hright :
      (∫ x in Φ '' D, (O (G (Φinv x))) i * φ x ∂volume) =
        ∫ y in D, inner ℝ (G y) v * ψ y ∂volume := by
    rw [hpres.setIntegral_image_emb H.measurableEmbedding
      (fun x => (O (G (Φinv x))) i * φ x) D]
    apply setIntegral_congr_fun hD.measurableSet
    intro y hy
    dsimp only [Φinv, Φ]
    rw [cuspRigidPhaseMap_leftInv O q₀ y, hcoord y]
  exact hleft.trans (hdir.trans (congrArg Neg.neg hright.symm))

set_option linter.style.haveILetI false in
private theorem cuspLocallyMemLpOn_to_locallyIntegrable {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set (Phase d))
    (hD : IsOpen D) (f : Phase d → E)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : volume K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  haveI cuspRigidLocalFiniteMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem cuspRigidPhaseHasWeakTransport {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (Phase d))
    (hD : IsOpen D) (u : Phase d → ℝ) (G : Phase d → Pos d)
    (hWeak : GKEK.HasWeakMomentumGradientOn D u G) :
    GKEK.HasWeakMomentumGradientOn (cuspRigidPhaseMap O q₀ '' D)
      (fun x => u (cuspRigidPhaseMapInv O q₀ x))
      (fun x => O (G (cuspRigidPhaseMapInv O q₀ x))) := by
  rcases hWeak with ⟨-, hGmeas, huMem, hGMem, hIBP⟩
  let Φ := cuspRigidPhaseMap O q₀
  let Φinv := cuspRigidPhaseMapInv O q₀
  let H := cuspRigidPhaseHomeomorph O q₀
  have hDimage : IsOpen (Φ '' D) := H.isOpenMap D hD
  have huLoc := cuspLocallyMemLpOn_to_locallyIntegrable D hD u huMem
  have hGLoc := cuspLocallyMemLpOn_to_locallyIntegrable D hD G hGMem
  have hCusp : CuspWeakMomentumGradientOn D u G := ⟨hD, huLoc, hGLoc, hIBP⟩
  have htrans := cuspRigidPhaseCuspWeakTransport O q₀ D hD u G hCusp
  have hGMem' := cuspRigidPhaseMapLocallyMemLp O q₀ D G hGMem
  have hGMemImage : GKEK.LocallyMemLpOn volume (Φ '' D)
      (fun x => O (G (Φinv x))) := by
    intro K hK hKD
    have h := (hGMem' K hK hKD).continuousLinearMap_comp
      O.toLinearIsometry.toContinuousLinearMap
    have hEq : (fun x => O (G (Φinv x))) =
        O.toLinearIsometry.toContinuousLinearMap ∘ fun x => G (Φinv x) := by
      funext x
      rfl
    rw [hEq]
    exact h
  have hpresD : MeasurePreserving Φ (volume.restrict D) (volume.restrict (Φ '' D)) :=
    (cuspRigidPhaseMap_measurePreserving O q₀).restrict_image_emb H.measurableEmbedding D
  have hpresInvD := MeasurePreserving.symm H.toMeasurableEquiv hpresD
  have hGpull : AEStronglyMeasurable (fun x => G (Φinv x)) (volume.restrict (Φ '' D)) := by
    exact (hpresInvD.aestronglyMeasurable_comp_iff H.symm.measurableEmbedding).mpr hGmeas
  have hGmeas' : AEStronglyMeasurable (fun x => O (G (Φinv x)))
      (volume.restrict (Φ '' D)) := by
    have h := O.toLinearIsometry.continuous.comp_aestronglyMeasurable hGpull
    change AEStronglyMeasurable
      (O.toLinearIsometry.toContinuousLinearMap ∘ fun x => G (Φinv x)) _ at h
    have hEq : (fun x => O (G (Φinv x))) =
        O.toLinearIsometry.toContinuousLinearMap ∘ fun x => G (Φinv x) := by
      funext x
      rfl
    rw [hEq]
    exact h
  rcases htrans with ⟨-, -, -, hIBP'⟩
  exact ⟨hDimage, hGmeas',
    cuspRigidPhaseMapLocallyMemLp O q₀ D u huMem,
    hGMemImage, hIBP'⟩

private noncomputable def cuspRigidSpacetimeMap {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ℝ × Phase d → ℝ × Phase d :=
  fun z => (z.1, cuspRigidPhaseMap O q₀ z.2)

private noncomputable def cuspRigidSpacetimeMapInv {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) : ℝ × Phase d → ℝ × Phase d :=
  fun z => (z.1, cuspRigidPhaseMapInv O q₀ z.2)

private theorem cuspRigidSpacetimeMap_leftInv {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (z : ℝ × Phase d) :
    cuspRigidSpacetimeMapInv O q₀ (cuspRigidSpacetimeMap O q₀ z) = z := by
  ext <;> simp [cuspRigidSpacetimeMap, cuspRigidSpacetimeMapInv,
    cuspRigidPhaseMap_leftInv]

private theorem cuspRigidSpacetimeMap_rightInv {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (z : ℝ × Phase d) :
    cuspRigidSpacetimeMap O q₀ (cuspRigidSpacetimeMapInv O q₀ z) = z := by
  ext <;> simp [cuspRigidSpacetimeMap, cuspRigidSpacetimeMapInv,
    cuspRigidPhaseMap_rightInv]

private theorem cuspRigidSpacetimeMap_continuous {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Continuous (cuspRigidSpacetimeMap O q₀) := by
  exact continuous_fst.prodMk
    ((cuspRigidPhaseMap_continuous O q₀).comp continuous_snd)

private theorem cuspRigidSpacetimeMapInv_continuous {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Continuous (cuspRigidSpacetimeMapInv O q₀) := by
  exact continuous_fst.prodMk
    ((cuspRigidPhaseMapInv_continuous O q₀).comp continuous_snd)

private theorem cuspRigidSpacetimeMap_contDiff {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ContDiff ℝ ∞ (cuspRigidSpacetimeMap O q₀) := by
  exact contDiff_fst.prodMk
    ((cuspRigidPhaseMap_contDiff O q₀).comp contDiff_snd)

private theorem cuspRigidSpacetimeMapInv_contDiff {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ContDiff ℝ ∞ (cuspRigidSpacetimeMapInv O q₀) := by
  exact contDiff_fst.prodMk
    ((cuspRigidPhaseMapInv_contDiff O q₀).comp contDiff_snd)

private noncomputable def cuspRigidSpacetimeHomeomorph {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) : ℝ × Phase d ≃ₜ ℝ × Phase d :=
  Homeomorph.mk
    { toFun := cuspRigidSpacetimeMap O q₀
      invFun := cuspRigidSpacetimeMapInv O q₀
      left_inv := cuspRigidSpacetimeMap_leftInv O q₀
      right_inv := cuspRigidSpacetimeMap_rightInv O q₀ }
    (cuspRigidSpacetimeMap_continuous O q₀)
    (cuspRigidSpacetimeMapInv_continuous O q₀)

private theorem cuspRigidSpacetimeMap_measurePreserving {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    MeasurePreserving (cuspRigidSpacetimeMap O q₀)
      (volume : Measure (ℝ × Phase d)) volume := by
  have hprod : MeasurePreserving (cuspRigidSpacetimeMap O q₀)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
    have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (cuspRigidPhaseMap_measurePreserving O q₀)
    have hmap : cuspRigidSpacetimeMap O q₀ =
        Prod.map id (cuspRigidPhaseMap O q₀) := by
      funext z
      cases z
      rfl
    rw [hmap]
    exact h
  simpa only [Measure.volume_eq_prod ℝ (Phase d)] using hprod

private theorem cuspRigidSpacetimeTest_comp {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (φ : ℝ × Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    GKEK.IsSmoothCompactTimePhaseTest (fun z => φ (cuspRigidSpacetimeMap O q₀ z)) := by
  constructor
  · exact hφ.1.comp (cuspRigidSpacetimeMap_contDiff O q₀)
  · exact hφ.2.comp_homeomorph (cuspRigidSpacetimeHomeomorph O q₀)

private theorem cuspRigidSpacetimeTest_support {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (ℝ × Phase d))
    (φ : ℝ × Phase d → ℝ)
    (hsupp : tsupport φ ⊆ cuspRigidSpacetimeMap O q₀ '' D) :
    tsupport (fun z => φ (cuspRigidSpacetimeMap O q₀ z)) ⊆ D := by
  have hfun : (fun z => φ (cuspRigidSpacetimeMap O q₀ z)) =
      φ ∘ cuspRigidSpacetimeHomeomorph O q₀ := rfl
  rw [hfun, tsupport_comp_eq_preimage φ (cuspRigidSpacetimeHomeomorph O q₀)]
  intro z hz
  rcases hsupp hz with ⟨y, hy, heq⟩
  have hzy : y = z := by
    calc
      y = cuspRigidSpacetimeMapInv O q₀ (cuspRigidSpacetimeMap O q₀ y) := by
        rw [cuspRigidSpacetimeMap_leftInv]
      _ = cuspRigidSpacetimeMapInv O q₀ (cuspRigidSpacetimeMap O q₀ z) := congrArg _ heq
      _ = z := cuspRigidSpacetimeMap_leftInv O q₀ z
  exact hzy ▸ hy

private theorem cuspRigidSpacetimeMapLocallyMemLp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (ℝ × Phase d))
    (f : ℝ × Phase d → E) (hf : GKEK.LocallyMemLpOn volume D f) :
    GKEK.LocallyMemLpOn volume (cuspRigidSpacetimeMap O q₀ '' D)
      (fun z => f (cuspRigidSpacetimeMapInv O q₀ z)) := by
  intro K hK hKD
  let H := cuspRigidSpacetimeHomeomorph O q₀
  let Kpre := cuspRigidSpacetimeMapInv O q₀ '' K
  have hKpre : IsCompact Kpre := hK.image (cuspRigidSpacetimeMapInv_continuous O q₀)
  have hKpreD : Kpre ⊆ D := by
    rintro x ⟨y, hy, rfl⟩
    rcases hKD hy with ⟨z, hz, heq⟩
    have : cuspRigidSpacetimeMapInv O q₀ y = z := by
      rw [← heq]
      exact cuspRigidSpacetimeMap_leftInv O q₀ z
    exact this ▸ hz
  have hmem := hf Kpre hKpre hKpreD
  have hKimage : cuspRigidSpacetimeMap O q₀ '' Kpre = K := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨w, hw, rfl⟩
      simpa only [cuspRigidSpacetimeMap_rightInv] using hw
    · intro hz
      exact ⟨cuspRigidSpacetimeMapInv O q₀ z,
        ⟨z, hz, rfl⟩, cuspRigidSpacetimeMap_rightInv O q₀ z⟩
  have hpres := (cuspRigidSpacetimeMap_measurePreserving O q₀).restrict_image_emb
    H.measurableEmbedding Kpre
  have hpres' : MeasurePreserving (cuspRigidSpacetimeMap O q₀)
      (volume.restrict Kpre) (volume.restrict K) := by
    simpa only [hKimage] using hpres
  have hpresInv := MeasurePreserving.symm H.toMeasurableEquiv
    (cuspRigidSpacetimeMap_measurePreserving O q₀)
  have hpresInv' : MeasurePreserving (cuspRigidSpacetimeMapInv O q₀)
      (volume.restrict K) (volume.restrict Kpre) := by
    have h := hpresInv.restrict_image_emb H.symm.measurableEmbedding K
    convert h using 1 <;> rfl
  have hcomp := hmem.comp_measurePreserving hpresInv'
  have hfun : (fun z => f (cuspRigidSpacetimeMapInv O q₀ z)) = f ∘ H.symm := by
    funext z
    rfl
  simpa only [Function.comp_def, hfun] using hcomp

private theorem cuspRigidSpacetimeMapLocallyIntegrable {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (ℝ × Phase d))
    (hD : IsOpen D) (f : ℝ × Phase d → E)
    (hf : LocallyIntegrableOn f D volume) :
    LocallyIntegrableOn (fun z => f (cuspRigidSpacetimeMapInv O q₀ z))
      (cuspRigidSpacetimeMap O q₀ '' D) volume := by
  have hD' : IsOpen (cuspRigidSpacetimeMap O q₀ '' D) :=
    (cuspRigidSpacetimeHomeomorph O q₀).isOpenMap D hD
  rw [locallyIntegrableOn_iff hD'.isLocallyClosed]
  intro K hKD hK
  let Kpre := cuspRigidSpacetimeMapInv O q₀ '' K
  have hKpre : IsCompact Kpre := hK.image (cuspRigidSpacetimeMapInv_continuous O q₀)
  have hKpreD : Kpre ⊆ D := by
    rintro x ⟨y, hy, rfl⟩
    rcases hKD hy with ⟨z, hz, heq⟩
    rw [← heq, cuspRigidSpacetimeMap_leftInv]
    exact hz
  have hmem : IntegrableOn f Kpre volume := hf.integrableOn_compact_subset hKpreD hKpre
  have hpresInv := MeasurePreserving.symm (cuspRigidSpacetimeHomeomorph O q₀).toMeasurableEquiv
    (cuspRigidSpacetimeMap_measurePreserving O q₀)
  have hpresInv' : MeasurePreserving (cuspRigidSpacetimeMapInv O q₀)
      (volume.restrict K) (volume.restrict Kpre) := by
    have h := hpresInv.restrict_image_emb
      (cuspRigidSpacetimeHomeomorph O q₀).symm.measurableEmbedding K
    convert h using 1 <;> rfl
  have hmemRestr : Integrable f (volume.restrict Kpre) := by
    simpa only [IntegrableOn] using hmem
  have hmem' : Integrable (f ∘ cuspRigidSpacetimeMapInv O q₀) (volume.restrict K) :=
    hpresInv'.integrable_comp_of_integrable hmemRestr
  convert hmem' using 1
  rfl

private noncomputable def cuspSpacetimeMomentumEmbedCLM {d : ℕ} :
    Pos d →L[ℝ] (ℝ × Phase d) :=
  (ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp cuspMomentumEmbedCLM

private theorem cuspSpacetimeMomentumEmbedCLM_apply {d : ℕ} (p : Pos d) :
    cuspSpacetimeMomentumEmbedCLM p = (0, Phase.mk 0 p) := by
  simp [cuspSpacetimeMomentumEmbedCLM, cuspMomentumEmbedL_apply, Phase.mk]

private theorem cuspSpacetimeMomentumSlice_hasFDeriv {d : ℕ}
    (t : ℝ) (q p : Pos d) :
    HasFDerivAt (fun y : Pos d => (t, Phase.mk q y))
      cuspSpacetimeMomentumEmbedCLM p := by
  have h := cuspSpacetimeMomentumEmbedCLM.hasFDerivAt (x := p)
  convert h.add_const (t, Phase.mk q 0) using 1
  funext y
  rw [cuspSpacetimeMomentumEmbedCLM_apply]
  ext
  · simp
  · change WithLp.toLp 2 (q, y) = WithLp.toLp 2 (0, y) + WithLp.toLp 2 (q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp

private theorem cuspSpacetimeMomentumPartial_eq_fderiv {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial φ i z =
      fderiv ℝ φ z (0, Phase.mk 0 (EuclideanSpace.single i (1 : ℝ))) := by
  have hE := cuspSpacetimeMomentumSlice_hasFDeriv z.1 z.2.q z.2.p
  have hpoint : (z.1, Phase.mk z.2.q z.2.p) = z := by
    congr 1
  have hφz : DifferentiableAt ℝ φ (z.1, Phase.mk z.2.q z.2.p) := by
    simpa only [hpoint] using hφ.differentiable (by simp) z
  have hcomp := hφz.hasFDerivAt.comp z.2.p hE
  have hderiv := hcomp.fderiv
  calc
    GKEK.spacetimeMomentumPartial φ i z =
        fderiv ℝ (fun p : Pos d => φ (z.1, Phase.mk z.2.q p)) z.2.p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ φ (z.1, Phase.mk z.2.q z.2.p)
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
      change (fderiv ℝ (φ ∘ (fun p : Pos d => (z.1, Phase.mk z.2.q p))) z.2.p)
        (EuclideanSpace.single i 1) = _
      rw [hderiv]
      simp only [ContinuousLinearMap.comp_apply, cuspSpacetimeMomentumEmbedCLM_apply]
    _ = fderiv ℝ φ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by rw [hpoint]

private theorem cuspSpacetimeMomentumPartial_continuous {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  have h := hφ.1.continuous_fderiv_apply (by simp)
  have hcomp : Continuous (fun z : ℝ × Phase d =>
      (fderiv ℝ φ z) (0, Phase.mk 0 (EuclideanSpace.single i (1 : ℝ)))) := by
    exact h.comp (continuous_id.prodMk continuous_const)
  convert hcomp using 1
  funext z
  exact cuspSpacetimeMomentumPartial_eq_fderiv φ hφ.1 i z

private theorem cuspSpacetimeMomentumPartial_hasCompactSupport {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (i : Fin d) :
    HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  have hEq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext z
    exact cuspSpacetimeMomentumPartial_eq_fderiv φ hφ.1 i z
  rw [hEq]
  exact hφ.2.fderiv_apply ℝ (0, Phase.mk 0 (EuclideanSpace.single i 1))

private theorem cuspSpacetimeMomentumPartial_tsupport_subset {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  have hEq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext z
    exact cuspSpacetimeMomentumPartial_eq_fderiv φ hφ.1 i z
  rw [hEq]
  exact tsupport_fderiv_apply_subset ℝ _

private theorem cuspSpacetimeMomentumPartial_rigidPullback {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (φ : ℝ × Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (z : ℝ × Phase d) :
    fderiv ℝ (fun p : Pos d =>
      φ (cuspRigidSpacetimeMap O q₀ (z.1, Phase.mk z.2.q p))) z.2.p
        (O.symm (EuclideanSpace.single i 1)) =
      GKEK.spacetimeMomentumPartial φ i (cuspRigidSpacetimeMap O q₀ z) := by
  let qPrime := O (z.2.q - q₀)
  let g : Pos d → ℝ := fun p => φ (z.1, Phase.mk qPrime p)
  have hslice : (fun p : Pos d =>
      φ (cuspRigidSpacetimeMap O q₀ (z.1, Phase.mk z.2.q p))) = g ∘ O := by
    funext p
    simp [g, qPrime, cuspRigidSpacetimeMap, cuspRigidPhaseMap_apply, Phase.mk,
      Phase.q, Phase.p]
  have hEmbed : DifferentiableAt ℝ (fun p : Pos d => (z.1, Phase.mk qPrime p))
      (O z.2.p) := (cuspSpacetimeMomentumSlice_hasFDeriv z.1 qPrime (O z.2.p)).differentiableAt
  have hφy : DifferentiableAt ℝ φ (z.1, Phase.mk qPrime (O z.2.p)) :=
    hφ.differentiable (by simp) (z.1, Phase.mk qPrime (O z.2.p))
  have hg : DifferentiableAt ℝ g (O z.2.p) := DifferentiableAt.comp _ hφy hEmbed
  have hO : DifferentiableAt ℝ (O : Pos d → Pos d) z.2.p :=
    O.toLinearIsometry.toContinuousLinearMap.differentiableAt
  have hOder := O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt (x := z.2.p)
  have hOder' : fderiv ℝ (O : Pos d → Pos d) z.2.p =
      O.toLinearIsometry.toContinuousLinearMap := by
    change fderiv ℝ O.toLinearIsometry.toContinuousLinearMap z.2.p = _
    exact hOder.fderiv
  have hchain : fderiv ℝ (g ∘ O) z.2.p =
      (fderiv ℝ g (O z.2.p)).comp O.toLinearIsometry.toContinuousLinearMap := by
    rw [fderiv_comp (f := O) (g := g) (x := z.2.p) hg hO, hOder']
  rw [hslice, hchain]
  change (fderiv ℝ g (O z.2.p))
      (O.toLinearIsometry.toContinuousLinearMap (O.symm (EuclideanSpace.single i 1))) = _
  rw [show O.toLinearIsometry.toContinuousLinearMap (O.symm (EuclideanSpace.single i 1)) =
      EuclideanSpace.single i 1 by simp]
  simp [g, cuspRigidSpacetimeMap, cuspRigidPhaseMap_apply, qPrime, Phase.mk,
    Phase.q, Phase.p, GKEK.spacetimeMomentumPartial]

private theorem cuspSpacetimeIntegrableOn_mul_compactTest {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f g : ℝ × Phase d → ℝ)
    (hf : LocallyIntegrableOn f D volume) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ D) :
    IntegrableOn (fun z => f z * g z) D volume := by
  let K := tsupport g
  have hK : IsCompact K := hgc
  have hKD : K ⊆ D := hgs
  have hbase : IntegrableOn f K volume := hf.integrableOn_compact_subset hKD hK
  have hprodK : IntegrableOn (fun z => f z * g z) K volume :=
    hbase.mul_continuousOn hg.continuousOn hK
  have hprodSupport : Function.support (fun z => f z * g z) ⊆ K :=
    (subset_tsupport _).trans (tsupport_mul_subset_right.trans (by rfl))
  have hprodD : IntegrableOn (fun z => f z * g z)
      (D ∩ Function.support (fun z => f z * g z)) volume :=
    hprodK.mono_set (inter_subset_right.trans hprodSupport)
  exact IntegrableOn.of_inter_support hD.measurableSet hprodD

private theorem cuspSpacetimeMomentumDirectionalIBP {d : ℕ} (D : Set (ℝ × Phase d))
    (hD : IsOpen D) (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hu : LocallyIntegrableOn u D volume) (hG : LocallyIntegrableOn G D volume)
    (hIBP : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D → ∀ i,
      ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        -∫ z in D, G z i * φ z ∂volume)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hsupp : tsupport φ ⊆ D) (v : Pos d) :
    ∫ z in D, u z * fderiv ℝ (fun p : Pos d => φ (z.1, Phase.mk z.2.q p)) z.2.p v
        ∂volume = -∫ z in D, inner ℝ (G z) v * φ z ∂volume := by
  let s : Finset (Fin d) := Finset.univ
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v |>.symm
  have hderiv (z : ℝ × Phase d) :
      fderiv ℝ (fun p : Pos d => φ (z.1, Phase.mk z.2.q p)) z.2.p v =
        ∑ i : Fin d, v i * GKEK.spacetimeMomentumPartial φ i z := by
    calc
      _ = fderiv ℝ (fun p : Pos d => φ (z.1, Phase.mk z.2.q p)) z.2.p
          (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) := congrArg _ hv
      _ = ∑ i : Fin d, v i * GKEK.spacetimeMomentumPartial φ i z := by
        rw [map_sum]
        simp [GKEK.spacetimeMomentumPartial, smul_eq_mul]
  have hinner (z : ℝ × Phase d) : inner ℝ (G z) v = ∑ i : Fin d, v i * G z i := by
    simp [PiLp.inner_apply]
  have hleft : ∀ i ∈ s,
      IntegrableOn (fun z => v i * (u z * GKEK.spacetimeMomentumPartial φ i z)) D volume := by
    intro i hi
    apply (cuspSpacetimeIntegrableOn_mul_compactTest D hD u
      (fun z => GKEK.spacetimeMomentumPartial φ i z) hu
      (cuspSpacetimeMomentumPartial_continuous φ hφ i)
      (cuspSpacetimeMomentumPartial_hasCompactSupport φ hφ i)
      ((cuspSpacetimeMomentumPartial_tsupport_subset φ hφ i).trans hsupp)).const_mul
  have hGcomp (i : Fin d) : LocallyIntegrableOn (fun z => G z i) D volume := by
    let L : Pos d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have h := L.locallyIntegrableOn_comp hG
    have hEq : L ∘ G = fun z => G z i := by
      funext z
      change (EuclideanSpace.proj (𝕜 := ℝ) i) (G z) = (G z).ofLp i
      rfl
    rw [← hEq]
    exact h
  have hright : ∀ i ∈ s,
      IntegrableOn (fun z => v i * (G z i * φ z)) D volume := by
    intro i hi
    apply (cuspSpacetimeIntegrableOn_mul_compactTest D hD (fun z => G z i) φ
      (hGcomp i) hφ.1.continuous hφ.2 hsupp).const_mul
  rw [show (fun z => u z *
      fderiv ℝ (fun p : Pos d => φ (z.1, Phase.mk z.2.q p)) z.2.p v) =
        fun z => ∑ i ∈ s, v i * (u z * GKEK.spacetimeMomentumPartial φ i z) by
    funext z
    rw [hderiv]
    simp [s, Finset.mul_sum, mul_assoc, mul_comm]]
  rw [integral_finsetSum s hleft]
  rw [show (fun z => inner ℝ (G z) v * φ z) =
      fun z => ∑ i ∈ s, v i * (G z i * φ z) by
    funext z
    rw [hinner]
    simp [s, Finset.mul_sum, mul_left_comm, mul_comm]]
  rw [integral_finsetSum s hright]
  simp_rw [integral_const_mul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hIBP φ hφ hsupp i]
  ring

private theorem cuspRigidSpacetimeCuspWeakTransport {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (ℝ × Phase d))
    (hD : IsOpen D) (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hWeak : CuspWeakMomentumGradientSpacetimeOn D u G) :
    CuspWeakMomentumGradientSpacetimeOn (cuspRigidSpacetimeMap O q₀ '' D)
      (fun z => u (cuspRigidSpacetimeMapInv O q₀ z))
      (fun z => O (G (cuspRigidSpacetimeMapInv O q₀ z))) := by
  rcases hWeak with ⟨-, hu, hG, hIBP⟩
  let Φ := cuspRigidSpacetimeMap O q₀
  let Φinv := cuspRigidSpacetimeMapInv O q₀
  let H := cuspRigidSpacetimeHomeomorph O q₀
  have hDimage : IsOpen (Φ '' D) := H.isOpenMap D hD
  have hpres := cuspRigidSpacetimeMap_measurePreserving O q₀
  have hGimage : LocallyIntegrableOn (fun z => O (G (Φinv z))) (Φ '' D) volume := by
    have hG' := cuspRigidSpacetimeMapLocallyIntegrable O q₀ D hD G hG
    have hG'' := O.toLinearIsometry.toContinuousLinearMap.locallyIntegrableOn_comp hG'
    have hEq : (fun z => O (G (Φinv z))) =
        O.toLinearIsometry.toContinuousLinearMap ∘ fun z => G (Φinv z) := by
      funext z
      rfl
    rw [hEq]
    exact hG''
  refine ⟨hDimage,
    cuspRigidSpacetimeMapLocallyIntegrable O q₀ D hD u hu,
    hGimage, ?_⟩
  intro φ hφ hsupp i
  let ψ : ℝ × Phase d → ℝ := fun z => φ (Φ z)
  have hψ : GKEK.IsSmoothCompactTimePhaseTest ψ := cuspRigidSpacetimeTest_comp O q₀ φ hφ
  have hψsupp : tsupport ψ ⊆ D := cuspRigidSpacetimeTest_support O q₀ D φ hsupp
  let v := O.symm (EuclideanSpace.single i (1 : ℝ))
  have hdir := cuspSpacetimeMomentumDirectionalIBP D hD u G hu hG hIBP
    ψ hψ hψsupp v
  have hder (y : ℝ × Phase d) :
      GKEK.spacetimeMomentumPartial φ i (Φ y) =
        fderiv ℝ (fun p : Pos d => ψ (y.1, Phase.mk y.2.q p)) y.2.p v := by
    simpa [ψ, Φ, v] using
      (cuspSpacetimeMomentumPartial_rigidPullback O q₀ φ hφ.1 i y).symm
  have hcoord (y : ℝ × Phase d) :
      (O (G y)) i = inner ℝ (G y) v := by
    calc
      (O (G y)) i = inner ℝ (O (G y)) (EuclideanSpace.single i (1 : ℝ)) := by
        simpa [EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.inner_basisFun_real (ι := Fin d) (O (G y)) i).symm
      _ = inner ℝ (G y) v := by
        rw [← O.inner_map_map (G y) v]
        simp [v]
  have hleft :
      (∫ z in Φ '' D, u (Φinv z) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ y in D, u y *
          fderiv ℝ (fun p : Pos d => ψ (y.1, Phase.mk y.2.q p)) y.2.p v ∂volume := by
    rw [hpres.setIntegral_image_emb H.measurableEmbedding
      (fun z => u (Φinv z) * GKEK.spacetimeMomentumPartial φ i z) D]
    apply setIntegral_congr_fun hD.measurableSet
    intro y hy
    dsimp only [Φinv, Φ]
    rw [cuspRigidSpacetimeMap_leftInv O q₀ y, hder y]
  have hright :
      (∫ z in Φ '' D, (O (G (Φinv z))) i * φ z ∂volume) =
        ∫ y in D, inner ℝ (G y) v * ψ y ∂volume := by
    rw [hpres.setIntegral_image_emb H.measurableEmbedding
      (fun z => (O (G (Φinv z))) i * φ z) D]
    apply setIntegral_congr_fun hD.measurableSet
    intro y hy
    dsimp only [Φinv, Φ]
    rw [cuspRigidSpacetimeMap_leftInv O q₀ y, hcoord y]
  exact hleft.trans (hdir.trans (congrArg Neg.neg hright.symm))

set_option linter.style.haveILetI false in
private theorem cuspSpacetimeLocallyMemLpOn_to_locallyIntegrable {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set (ℝ × Phase d))
    (hD : IsOpen D) (f : ℝ × Phase d → E)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : volume K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  haveI cuspRigidSpacetimeLocalFiniteMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem cuspRigidSpacetimeHasWeakTransport {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (ℝ × Phase d))
    (hD : IsOpen D) (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hWeak : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn (cuspRigidSpacetimeMap O q₀ '' D)
      (fun z => u (cuspRigidSpacetimeMapInv O q₀ z))
      (fun z => O (G (cuspRigidSpacetimeMapInv O q₀ z))) := by
  rcases hWeak with ⟨-, hGmeas, huMem, hGMem, hIBP⟩
  let Φ := cuspRigidSpacetimeMap O q₀
  let Φinv := cuspRigidSpacetimeMapInv O q₀
  let H := cuspRigidSpacetimeHomeomorph O q₀
  have hDimage : IsOpen (Φ '' D) := H.isOpenMap D hD
  have huLoc := cuspSpacetimeLocallyMemLpOn_to_locallyIntegrable D hD u huMem
  have hGLoc := cuspSpacetimeLocallyMemLpOn_to_locallyIntegrable D hD G hGMem
  have hCusp : CuspWeakMomentumGradientSpacetimeOn D u G := ⟨hD, huLoc, hGLoc, hIBP⟩
  have htrans := cuspRigidSpacetimeCuspWeakTransport O q₀ D hD u G hCusp
  have hGMem' := cuspRigidSpacetimeMapLocallyMemLp O q₀ D G hGMem
  have hGMemImage : GKEK.LocallyMemLpOn volume (Φ '' D)
      (fun z => O (G (Φinv z))) := by
    intro K hK hKD
    have h := (hGMem' K hK hKD).continuousLinearMap_comp
      O.toLinearIsometry.toContinuousLinearMap
    have hEq : (fun z => O (G (Φinv z))) =
        O.toLinearIsometry.toContinuousLinearMap ∘ fun z => G (Φinv z) := by
      funext z
      rfl
    rw [hEq]
    exact h
  have hpresD : MeasurePreserving Φ (volume.restrict D) (volume.restrict (Φ '' D)) :=
    (cuspRigidSpacetimeMap_measurePreserving O q₀).restrict_image_emb H.measurableEmbedding D
  have hpresInvD := MeasurePreserving.symm H.toMeasurableEquiv hpresD
  have hGpull : AEStronglyMeasurable (fun z => G (Φinv z)) (volume.restrict (Φ '' D)) := by
    exact (hpresInvD.aestronglyMeasurable_comp_iff H.symm.measurableEmbedding).mpr hGmeas
  have hGmeas' : AEStronglyMeasurable (fun z => O (G (Φinv z)))
      (volume.restrict (Φ '' D)) := by
    have h := O.toLinearIsometry.continuous.comp_aestronglyMeasurable hGpull
    change AEStronglyMeasurable
      (O.toLinearIsometry.toContinuousLinearMap ∘ fun z => G (Φinv z)) _ at h
    have hEq : (fun z => O (G (Φinv z))) =
        O.toLinearIsometry.toContinuousLinearMap ∘ fun z => G (Φinv z) := by
      funext z
      rfl
    rw [hEq]
    exact h
  rcases htrans with ⟨-, -, -, hIBP'⟩
  exact ⟨hDimage, hGmeas',
    cuspRigidSpacetimeMapLocallyMemLp O q₀ D u huMem,
    hGMemImage, hIBP'⟩

/-- The momentum gradient step in the proof of the transport of the cusp equations under rigid
changes of coordinates, sourced. Stationary and spacetime weak momentum-gradient representatives
transport under a rigid position rotation and translation, with the local- `L²` upgrade conditional
on its source premise. -/
theorem cuspRigidMomentumGradientTransport {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    let Φ : Phase d → Phase d := fun x => Phase.mk (O (x.q - q₀)) (O x.p)
    let Φinv : Phase d → Phase d := fun x => Phase.mk (O.symm x.q + q₀) (O.symm x.p)
    let Φₛ : ℝ × Phase d → ℝ × Phase d := fun z => (z.1, Φ z.2)
    let Φₛinv : ℝ × Phase d → ℝ × Phase d := fun z => (z.1, Φinv z.2)
    (∀ (D : Set (Phase d)) (_hD : IsOpen D) (u : Phase d → ℝ) (G : Phase d → Pos d),
      CuspWeakMomentumGradientOn D u G →
      (CuspWeakMomentumGradientOn (Φ '' D) (fun x => u (Φinv x))
          (fun x => O (G (Φinv x))) ∧
        (GKEK.HasWeakMomentumGradientOn D u G →
          GKEK.HasWeakMomentumGradientOn (Φ '' D) (fun x => u (Φinv x))
            (fun x => O (G (Φinv x)))))) ∧
    (∀ (Dₛ : Set (ℝ × Phase d)) (_hDₛ : IsOpen Dₛ)
      (uₛ : ℝ × Phase d → ℝ) (Gₛ : ℝ × Phase d → Pos d),
      CuspWeakMomentumGradientSpacetimeOn Dₛ uₛ Gₛ →
      (CuspWeakMomentumGradientSpacetimeOn (Φₛ '' Dₛ)
          (fun z => uₛ (Φₛinv z)) (fun z => O (Gₛ (Φₛinv z))) ∧
        (GKEK.HasWeakMomentumGradientSpacetimeOn Dₛ uₛ Gₛ →
          GKEK.HasWeakMomentumGradientSpacetimeOn (Φₛ '' Dₛ)
            (fun z => uₛ (Φₛinv z)) (fun z => O (Gₛ (Φₛinv z)))))) := by
  let Φ : Phase d → Phase d := fun x => Phase.mk (O (x.q - q₀)) (O x.p)
  let Φinv : Phase d → Phase d := fun x => Phase.mk (O.symm x.q + q₀) (O.symm x.p)
  let Φₛ : ℝ × Phase d → ℝ × Phase d := fun z => (z.1, Φ z.2)
  let Φₛinv : ℝ × Phase d → ℝ × Phase d := fun z => (z.1, Φinv z.2)
  have hΦ : Φ = cuspRigidPhaseMap O q₀ := by
    funext x
    exact (cuspRigidPhaseMap_apply O q₀ x).symm
  have hΦinv : Φinv = cuspRigidPhaseMapInv O q₀ := by
    funext x
    exact (cuspRigidPhaseMapInv_apply O q₀ x).symm
  have hΦₛ : Φₛ = cuspRigidSpacetimeMap O q₀ := by
    funext z
    cases z
    simp [Φₛ, Φ, hΦ, cuspRigidSpacetimeMap]
  have hΦₛinv : Φₛinv = cuspRigidSpacetimeMapInv O q₀ := by
    funext z
    cases z
    simp [Φₛinv, Φinv, hΦinv, cuspRigidSpacetimeMapInv]
  constructor
  · intro D _hD u G hWeak
    constructor
    · simpa only [Φ, Φinv, hΦ, cuspRigidPhaseMapInv_apply] using
        cuspRigidPhaseCuspWeakTransport O q₀ D hWeak.1 u G hWeak
    · intro hHas
      simpa only [Φ, Φinv, hΦ, cuspRigidPhaseMapInv_apply] using
        cuspRigidPhaseHasWeakTransport O q₀ D hHas.1 u G hHas
  · intro Dₛ _hDₛ uₛ Gₛ hWeak
    constructor
    · simpa only [Φₛ, Φₛinv, Φ, Φinv, hΦₛ, hΦ,
        cuspRigidSpacetimeMapInv, cuspRigidPhaseMapInv_apply] using
        cuspRigidSpacetimeCuspWeakTransport O q₀ Dₛ hWeak.1 uₛ Gₛ hWeak
    · intro hHas
      simpa only [Φₛ, Φₛinv, Φ, Φinv, hΦₛ, hΦ,
        cuspRigidSpacetimeMapInv, cuspRigidPhaseMapInv_apply] using
        cuspRigidSpacetimeHasWeakTransport O q₀ Dₛ hHas.1 uₛ Gₛ hHas

end GKEK.Internal.Cusp

end
