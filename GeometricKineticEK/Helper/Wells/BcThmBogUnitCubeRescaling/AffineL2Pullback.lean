/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Affine pullback of an L² norm for the Bogovskii cube rescaling
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem bcBogAffineMap_hasFDerivAt {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (X : GKEK.Pos d) :
    HasFDerivAt (fun x => c + ℓ • E x) (ℓ • E.toContinuousLinearMap) X := by
  have hE : HasFDerivAt (fun x : GKEK.Pos d => E x) E.toContinuousLinearMap X :=
    E.toContinuousLinearMap.hasFDerivAt
  have hscale : HasFDerivAt (fun y : GKEK.Pos d => ℓ • y)
      (ℓ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (E X) :=
    (hasFDerivAt_id (E X)).const_smul ℓ
  have hcomp := hscale.comp X hE
  have hlin : (ℓ • ContinuousLinearMap.id ℝ (GKEK.Pos d)).comp
      E.toContinuousLinearMap = ℓ • E.toContinuousLinearMap := by
    ext x
    simp
  simpa [hlin, ContinuousLinearMap.comp_apply] using hcomp.const_add c

private theorem bcBogAffineMap_det {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    |(ℓ • E.toContinuousLinearMap).det| = ℓ ^ d := by
  rw [← LinearMap.normDet_eq_abs_det]
  change (ℓ • E.toLinearMap).normDet = ℓ ^ d
  rw [LinearMap.normDet_smul]
  have hmaps : E.toLinearEquiv.toLinearMap = E.toLinearIsometry.toLinearMap := by
    ext x
    rfl
  have hE : E.toLinearEquiv.toLinearMap.normDet = 1 := by
    rw [hmaps]
    exact E.toLinearIsometry.normDet_eq_one
  rw [hE]
  simp [abs_of_pos hℓ]

private def bcBogAffineHomeomorph {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : ℓ ≠ 0) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    GKEK.Pos d ≃ₜ GKEK.Pos d :=
  (E.toHomeomorph.trans (Homeomorph.smulOfNeZero ℓ hℓ)).trans (Homeomorph.addLeft c)

private theorem bcBogAffineMap_volume {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    Measure.map (fun X : GKEK.Pos d => c + E (ℓ • X)) volume =
      (ENNReal.ofReal (ℓ ^ d))⁻¹ • volume := by
  let f : GKEK.Pos d → GKEK.Pos d := fun X => c + ℓ • E X
  let A : ℝ≥0∞ := ENNReal.ofReal (ℓ ^ d)
  let hhomeo := bcBogAffineHomeomorph c ℓ hℓ.ne' E
  have hf' : ∀ X ∈ (Set.univ : Set (GKEK.Pos d)),
      HasFDerivWithinAt f (ℓ • E.toContinuousLinearMap) Set.univ X := by
    intro X _
    exact (bcBogAffineMap_hasFDerivAt c ℓ E X).hasFDerivWithinAt
  have hhomeo_eq_f (X : GKEK.Pos d) : hhomeo X = f X := by
    simp [hhomeo, f, bcBogAffineHomeomorph]
  have hinj : InjOn f Set.univ := by
    intro X _ Y _ hXY
    apply hhomeo.injective
    calc
      hhomeo X = f X := hhomeo_eq_f X
      _ = f Y := hXY
      _ = hhomeo Y := (hhomeo_eq_f Y).symm
  have hdet (X : GKEK.Pos d) :
      |(ℓ • E.toContinuousLinearMap).det| = ℓ ^ d :=
    bcBogAffineMap_det ℓ hℓ E
  have hdetFun : (fun X : GKEK.Pos d =>
      ENNReal.ofReal |(ℓ • E.toContinuousLinearMap).det|) = fun _ => A := by
    funext X
    simp [A, hdet X]
  have hchange := map_withDensity_abs_det_fderiv_eq_addHaar volume
    (nullMeasurableSet_univ : NullMeasurableSet Set.univ volume) hf' hinj
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨X, hX⟩ := hhomeo.surjective y
    exact ⟨X, (hhomeo_eq_f X).symm.trans hX⟩
  have himage : f '' (Set.univ : Set (GKEK.Pos d)) = Set.univ :=
    Set.image_univ_of_surjective hsurj
  have hglobal : Measure.map f (A • volume) = volume := by
    simpa [f, A, hdetFun, himage] using hchange
  have hglobal' : A • Measure.map f volume = volume := by
    rw [Measure.map_smul A (by fun_prop : AEMeasurable f volume)] at hglobal
    exact hglobal
  have hA0 : A ≠ 0 := by
    dsimp [A]
    exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hℓ _)
  have hAtop : A ≠ ⊤ := by
    dsimp [A]
    exact ENNReal.ofReal_ne_top
  have hmapf : Measure.map f volume = A⁻¹ • volume := by
    calc
      Measure.map f volume = A⁻¹ • (A • Measure.map f volume) := by
        rw [smul_smul, ENNReal.inv_mul_cancel hA0 hAtop, one_smul]
      _ = A⁻¹ • volume := by rw [hglobal']
  have hfun : (fun X : GKEK.Pos d => c + E (ℓ • X)) = f := by
    funext X
    simp [f]
  rw [hfun]
  exact hmapf

/-- The unit cube rescaling step in the proof of the Bogovskii right inverse on a cube gives the
exact L² scaling under the affine edge-coordinate map. -/
theorem bc_bog_eLpNorm_affine_pullback {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (Q : Set (GKEK.Pos d)) (g : GKEK.Pos d → ℝ) :
    let edgeMap : GKEK.Pos d → GKEK.Pos d := fun X => c + E (ℓ • X)
    eLpNorm (g ∘ edgeMap) 2 (volume.restrict (edgeMap ⁻¹' Q)) =
      ((ENNReal.ofReal (ℓ ^ d))⁻¹) ^ (1 / 2 : ℝ) *
        eLpNorm g 2 (volume.restrict Q) := by
  dsimp only
  let edgeMap : GKEK.Pos d → GKEK.Pos d := fun X => c + E (ℓ • X)
  let A : ℝ≥0∞ := ENNReal.ofReal (ℓ ^ d)
  let hhomeo : GKEK.Pos d ≃ₜ GKEK.Pos d :=
    bcBogAffineHomeomorph c ℓ hℓ.ne' E
  have hfun : edgeMap = hhomeo := by
    funext X
    simp [edgeMap, hhomeo, bcBogAffineHomeomorph]
  have hmap : Measure.map edgeMap (volume.restrict (edgeMap ⁻¹' Q)) =
      A⁻¹ • volume.restrict Q := by
    calc
      Measure.map edgeMap (volume.restrict (edgeMap ⁻¹' Q)) =
          Measure.map hhomeo (volume.restrict (hhomeo ⁻¹' Q)) := by
        rw [hfun]
      _ = (Measure.map hhomeo volume).restrict Q :=
        (hhomeo.measurableEmbedding.restrict_map volume Q).symm
      _ = (A⁻¹ • volume).restrict Q := by
        rw [show Measure.map hhomeo volume = A⁻¹ • volume from by
          rw [← hfun]
          simpa [edgeMap, A] using bcBogAffineMap_volume c ℓ hℓ E]
      _ = A⁻¹ • volume.restrict Q := Measure.restrict_smul _ _ _
  have hA0 : A ≠ 0 := by
    dsimp [A]
    exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hℓ _)
  have hAtop : A ≠ ⊤ := by
    dsimp [A]
    exact ENNReal.ofReal_ne_top
  have hAinv0 : A⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hAtop
  calc
    eLpNorm (g ∘ edgeMap) 2 (volume.restrict (edgeMap ⁻¹' Q)) =
        eLpNorm g 2 (Measure.map edgeMap (volume.restrict (edgeMap ⁻¹' Q))) := by
      rw [hfun]
      symm
      exact hhomeo.measurableEmbedding.eLpNorm_map_measure
    _ = eLpNorm g 2 (A⁻¹ • volume.restrict Q) := by rw [hmap]
    _ = ((ENNReal.ofReal (ℓ ^ d))⁻¹) ^ (1 / 2 : ℝ) *
        eLpNorm g 2 (volume.restrict Q) := by
      rw [eLpNorm_smul_measure_of_ne_zero hAinv0 g 2 (volume.restrict Q)]
      simp only [A]
      norm_num

end GKEK.Internal.Wells
