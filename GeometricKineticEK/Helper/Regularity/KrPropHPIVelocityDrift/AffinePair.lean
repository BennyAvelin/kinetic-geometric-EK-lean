/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Affine pair change of variables for the HPI velocity drift -/

@[expose] public section

open MeasureTheory ENNReal

namespace GKEK.Internal.Regularity

noncomputable section

private theorem hpiAffinePair_mapScaleRight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] [SFinite μ]
    (a : ℝ) (ha : a ≠ 0) :
    Measure.map (fun z : E × E => (z.1, a • z.2)) (μ.prod μ) =
      ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ) := by
  change Measure.map (Prod.map id (fun x : E => a • x)) (μ.prod μ) = _
  calc
    Measure.map (Prod.map id (fun x : E => a • x)) (μ.prod μ) =
        (Measure.map id μ).prod (Measure.map (fun x : E => a • x) μ) := by
      symm
      simpa only [Prod.map_apply, id_eq] using
        (Measure.map_prod_map μ μ measurable_id (measurable_const_smul a))
    _ = μ.prod (ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| • μ) := by
      rw [Measure.map_id, Measure.map_addHaar_smul μ ha]
    _ = ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ) := by
      rw [Measure.prod_smul_right]

private def hpiAffinePair_scaleRightEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    (a : ℝ) (ha : a ≠ 0) : E × E ≃ᵐ E × E :=
  (MeasurableEquiv.refl E).prodCongr
    ((Homeomorph.smul (Units.mk0 a ha)).toMeasurableEquiv)

private theorem hpiAffinePair_scaleRightEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    (a : ℝ) (ha : a ≠ 0) (x y : E) :
    hpiAffinePair_scaleRightEquiv a ha (x, y) = (x, a • y) := rfl

private def hpiAffinePair_addProdEquiv {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] : E × E ≃ᵐ E × E :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.shearAddRight E).trans MeasurableEquiv.prodComm)

private theorem hpiAffinePair_addProdEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] (x y : E) :
    hpiAffinePair_addProdEquiv (E := E) (x, y) = (x + y, y) := by
  simp [hpiAffinePair_addProdEquiv, MeasurableEquiv.shearAddRight,
    MeasurableEquiv.prodComm, Equiv.prodShear_apply]
  abel_nf

private def hpiAffinePair_shearFirstEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] (c : ℝ) : E × E ≃ᵐ E × E := by
  classical
  exact if hc : c = 0 then MeasurableEquiv.refl (E × E) else
    ((hpiAffinePair_scaleRightEquiv c hc).trans
      (hpiAffinePair_addProdEquiv (E := E))).trans
        (hpiAffinePair_scaleRightEquiv c⁻¹ (inv_ne_zero hc))

private theorem hpiAffinePair_shearFirstEquiv_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    (c : ℝ) (z : E × E) :
    hpiAffinePair_shearFirstEquiv c z = (z.1 + c • z.2, z.2) := by
  by_cases hc : c = 0
  · subst c
    simp [hpiAffinePair_shearFirstEquiv]
  · simp only [hpiAffinePair_shearFirstEquiv, dite_eq_right hc]
    change hpiAffinePair_scaleRightEquiv c⁻¹ (inv_ne_zero hc)
      (hpiAffinePair_addProdEquiv
        (hpiAffinePair_scaleRightEquiv c hc z)) = _
    rw [hpiAffinePair_scaleRightEquiv_apply, hpiAffinePair_addProdEquiv_apply,
      hpiAffinePair_scaleRightEquiv_apply]
    simp [smul_smul, hc]

private theorem hpiAffinePair_shearFirstMeasurePreserving {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableAdd₂ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] [Measure.IsAddRightInvariant μ]
    [SFinite μ] (c : ℝ) :
    MeasurePreserving (fun z : E × E => (z.1 + c • z.2, z.2)) (μ.prod μ) (μ.prod μ) := by
  by_cases hc : c = 0
  · subst c
    constructor
    · fun_prop
    · ext s hs
      simp
  let f₁ : E × E → E × E := fun z => (z.1, c • z.2)
  let f₂ : E × E → E × E := fun z => (z.1 + z.2, z.2)
  let f₃ : E × E → E × E := fun z => (z.1, c⁻¹ • z.2)
  have h₁ : Measure.map f₁ (μ.prod μ) =
      ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ) := by
    exact hpiAffinePair_mapScaleRight μ c hc
  have h₂ : MeasurePreserving f₂ (μ.prod μ) (μ.prod μ) := by
    change MeasurePreserving (fun z : E × E => (z.1 + z.2, z.2))
      (μ.prod μ) (μ.prod μ)
    exact measurePreserving_add_prod μ μ
  have h₃ : Measure.map f₃ (μ.prod μ) =
      ENNReal.ofReal |((c⁻¹) ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ) := by
    exact hpiAffinePair_mapScaleRight μ c⁻¹ (inv_ne_zero hc)
  have hcomp : f₃ ∘ f₂ ∘ f₁ = fun z : E × E => (z.1 + c • z.2, z.2) := by
    funext z
    simp [f₁, f₂, f₃, smul_smul, inv_mul_cancel₀ hc]
  refine ⟨?_, ?_⟩
  · fun_prop
  · calc
      Measure.map (fun z : E × E => (z.1 + c • z.2, z.2)) (μ.prod μ) =
          Measure.map f₃ (Measure.map f₂ (Measure.map f₁ (μ.prod μ))) := by
        rw [← hcomp]
        rw [← Measure.map_map (by fun_prop) (by fun_prop)]
        rw [← Measure.map_map (by fun_prop) (by fun_prop)]
      _ = ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| •
          (ENNReal.ofReal |(c⁻¹ ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ)) := by
        rw [h₁]
        rw [Measure.map_smul (μ := μ.prod μ) (f := f₂)
          (ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹|) (by fun_prop), h₂.map_eq]
        rw [Measure.map_smul (μ := μ.prod μ) (f := f₃)
          (ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹|) (by fun_prop), h₃]
      _ = μ.prod μ := by
        have hpow : ((c⁻¹) ^ Module.finrank ℝ E)⁻¹ = c ^ Module.finrank ℝ E := by
          rw [inv_pow, inv_inv]
        rw [hpow, smul_smul]
        have hcpos : 0 < |c| ^ Module.finrank ℝ E := by positivity
        rw [abs_inv, abs_pow]
        rw [ENNReal.ofReal_inv_of_pos hcpos]
        rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hcpos).ne'
          ENNReal.ofReal_ne_top, one_smul]

private def hpiAffinePair_shearSecondEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] (b : ℝ) : E × E ≃ᵐ E × E :=
  MeasurableEquiv.prodComm.trans
    ((hpiAffinePair_shearFirstEquiv b).trans MeasurableEquiv.prodComm)

private theorem hpiAffinePair_shearSecondEquiv_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    (b : ℝ) (z : E × E) :
    hpiAffinePair_shearSecondEquiv b z = (z.1, z.2 + b • z.1) := by
  change Prod.swap (hpiAffinePair_shearFirstEquiv b (Prod.swap z)) = _
  rw [hpiAffinePair_shearFirstEquiv_apply]
  simp [Prod.swap]

private def hpiAffinePair_shiftSecondEquiv {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E] (c : E) :
    E × E ≃ᵐ E × E :=
  (MeasurableEquiv.refl E).prodCongr (Homeomorph.addRight c).toMeasurableEquiv

private theorem hpiAffinePair_shiftSecondEquiv_apply {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [OpensMeasurableSpace E] (c x y : E) :
    hpiAffinePair_shiftSecondEquiv c (x, y) = (x, y + c) := by
  change (x, Equiv.addRight c y) = (x, y + c)
  rfl

private theorem hpiAffinePair_shiftSecondMeasurePreserving {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    [SFinite μ] (c : E) :
    MeasurePreserving (hpiAffinePair_shiftSecondEquiv c) (μ.prod μ) (μ.prod μ) := by
  have hshift : MeasurePreserving (fun x : E => x + c) μ μ := by
    constructor
    · fun_prop
    · simpa [add_comm] using
        (Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) c)
  have hprod := MeasurePreserving.prod (MeasurePreserving.id μ) hshift
  change MeasurePreserving (Prod.map id (fun x : E => x + c)) (μ.prod μ) (μ.prod μ)
  exact hprod

private theorem hpiAffinePair_mapEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableAdd₂ E] [MeasurableNeg E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] [Measure.IsAddRightInvariant μ]
    [SFinite μ] (a b k : ℝ) (c : E) (ha : a ≠ 0) :
    let L := fun z : E × E => a • z.2 + b • z.1 + c
    let F := fun z : E × E => (z.1 + k • L z, L z)
    ∃ e : E × E ≃ᵐ E × E,
      (∀ z, e z = F z) ∧
      Measure.map e (μ.prod μ) =
        ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ) := by
  let scale : E × E ≃ᵐ E × E := hpiAffinePair_scaleRightEquiv a ha
  let shearSecond : E × E ≃ᵐ E × E := hpiAffinePair_shearSecondEquiv b
  let shiftSecond : E × E ≃ᵐ E × E := hpiAffinePair_shiftSecondEquiv c
  let shearFirst : E × E ≃ᵐ E × E := hpiAffinePair_shearFirstEquiv k
  let L : E × E → E := fun z => a • z.2 + b • z.1 + c
  let F : E × E → E × E := fun z => (z.1 + k • L z, L z)
  let e : E × E ≃ᵐ E × E := (((scale.trans shearSecond).trans shiftSecond).trans shearFirst)
  have he (z : E × E) : e z = (z.1 + k • (a • z.2 + b • z.1 + c),
      a • z.2 + b • z.1 + c) := by
    change hpiAffinePair_shearFirstEquiv k
      (hpiAffinePair_shiftSecondEquiv c
        (hpiAffinePair_shearSecondEquiv b
          (hpiAffinePair_scaleRightEquiv a ha z))) = _
    rw [hpiAffinePair_shearFirstEquiv_apply, hpiAffinePair_shiftSecondEquiv_apply,
      hpiAffinePair_shearSecondEquiv_apply, hpiAffinePair_scaleRightEquiv_apply]
  have htail : MeasurePreserving ((shearSecond.trans shiftSecond).trans shearFirst)
      (μ.prod μ) (μ.prod μ) := by
    have hSwap : MeasurePreserving (MeasurableEquiv.prodComm : E × E ≃ᵐ E × E)
        (μ.prod μ) (μ.prod μ) := by
      change MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ)
      exact Measure.measurePreserving_swap
    have hFirst : MeasurePreserving (fun z : E × E => (z.1 + k • z.2, z.2))
        (μ.prod μ) (μ.prod μ) := hpiAffinePair_shearFirstMeasurePreserving μ k
    have hFirst' : MeasurePreserving shearFirst (μ.prod μ) (μ.prod μ) := by
      have heq : (shearFirst : E × E → E × E) =
          fun z => (z.1 + k • z.2, z.2) := by
        funext z
        exact hpiAffinePair_shearFirstEquiv_apply k z
      rw [heq]
      exact hFirst
    have hShearB : MeasurePreserving (fun z : E × E => (z.1 + b • z.2, z.2))
        (μ.prod μ) (μ.prod μ) := hpiAffinePair_shearFirstMeasurePreserving μ b
    have hShearB' : MeasurePreserving (hpiAffinePair_shearFirstEquiv b)
        (μ.prod μ) (μ.prod μ) := by
      have heq : (hpiAffinePair_shearFirstEquiv b : E × E → E × E) =
          fun z => (z.1 + b • z.2, z.2) := by
        funext z
        exact hpiAffinePair_shearFirstEquiv_apply b z
      rw [heq]
      exact hShearB
    have hSecondEquiv : MeasurePreserving shearSecond (μ.prod μ) (μ.prod μ) := by
      have hcomp : (shearSecond : E × E → E × E) =
          Prod.swap ∘ (hpiAffinePair_shearFirstEquiv b : E × E → E × E) ∘ Prod.swap := by
        rfl
      rw [hcomp]
      exact hSwap.comp (hShearB'.comp hSwap)
    have hShift := hpiAffinePair_shiftSecondMeasurePreserving μ c
    exact hFirst'.comp (hShift.comp hSecondEquiv)
  have hscale : Measure.map scale (μ.prod μ) =
      ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ) := by
    exact hpiAffinePair_mapScaleRight μ a ha
  have heq : (e : E × E → E × E) =
      ((shearSecond.trans shiftSecond).trans shearFirst) ∘ scale := by
    funext z
    rfl
  refine ⟨e, ?_, ?_⟩
  · intro z
    simpa [L, F] using he z
  · calc
      Measure.map e (μ.prod μ) =
      Measure.map ((shearSecond.trans shiftSecond).trans shearFirst)
            (Measure.map scale (μ.prod μ)) := by
        rw [heq, Measure.map_map (by fun_prop) (by fun_prop)]
      _ = Measure.map ((shearSecond.trans shiftSecond).trans shearFirst)
          (ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ)) := by rw [hscale]
      _ = ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ) := by
        rw [Measure.map_smul _ (by fun_prop), htail.map_eq]

private theorem hpiAffinePair_lintegralEquivBound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (e : α ≃ᵐ α) (k : ℝ≥0∞)
    (hmap : Measure.map e μ = k • μ) (A B : Set α) (H : α → ℝ≥0∞)
    (hImage : e '' A ⊆ B) :
    (∫⁻ x in A, H (e x) ∂μ) ≤ k * ∫⁻ y in B, H y ∂μ := by
  have hmapR : Measure.map e (μ.restrict A) = (Measure.map e μ).restrict (e '' A) := by
    rw [e.measurableEmbedding.restrict_map]
    simp
  calc
    ∫⁻ x in A, H (e x) ∂μ = k * ∫⁻ y in e '' A, H y ∂μ := by
      calc
        ∫⁻ x in A, H (e x) ∂μ = ∫⁻ x, H (e x) ∂μ.restrict A := rfl
        _ = ∫⁻ y, H y ∂Measure.map e (μ.restrict A) := by
          symm
          exact e.measurableEmbedding.lintegral_map H
        _ = ∫⁻ y in e '' A, H y ∂Measure.map e μ := by rw [← hmapR]
        _ = k * ∫⁻ y in e '' A, H y ∂μ := by
          rw [hmap, Measure.restrict_smul, lintegral_smul_measure]
          simp only [smul_eq_mul]
    _ ≤ k * ∫⁻ y in B, H y ∂μ := by
      exact mul_le_mul_of_nonneg_left (lintegral_mono_set hImage) (by positivity)

end

/-- The velocity drift step in the proof of the kinetic Poincaré inequality with error. The affine
map is a dilation in the second coordinate followed by measure preserving shears and a translation;
the restricted integral estimate follows from Haar scaling and monotonicity. -/
theorem hpi_setLIntegral_affinePair_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (a b k : ℝ) (c : E)
    (ha : a ≠ 0) (A B : Set (E × E)) (H : E × E → ℝ≥0∞) :
    let L := fun z : E × E => a • z.2 + b • z.1 + c
    let F := fun z : E × E => (z.1 + k • L z, L z)
    Set.MapsTo F A B →
      (∫⁻ z in A, H (F z) ∂(μ.prod μ)) ≤
        ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| *
          ∫⁻ z in B, H z ∂(μ.prod μ) := by
  let L : E × E → E := fun z => a • z.2 + b • z.1 + c
  let F : E × E → E × E := fun z => (z.1 + k • L z, L z)
  change Set.MapsTo F A B →
    (∫⁻ z in A, H (F z) ∂(μ.prod μ)) ≤
      ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| *
        ∫⁻ z in B, H z ∂(μ.prod μ)
  intro hMaps
  obtain ⟨e, he, hmap⟩ := hpiAffinePair_mapEquiv μ a b k c ha
  have hImage : e '' A ⊆ B := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    simpa only [he x] using hMaps hx
  calc
    (∫⁻ z in A, H (F z) ∂(μ.prod μ)) =
        ∫⁻ z in A, H (e z) ∂(μ.prod μ) := by
      apply lintegral_congr
      intro z
      rw [he z]
    _ ≤ ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| *
        ∫⁻ z in B, H z ∂(μ.prod μ) :=
      hpiAffinePair_lintegralEquivBound (μ.prod μ) e
        (ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹|) hmap A B H hImage

end GKEK.Internal.Regularity
