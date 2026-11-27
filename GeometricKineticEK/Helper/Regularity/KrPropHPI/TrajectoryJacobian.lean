/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.AffinePair
public import GeometricKineticEK.Frozen.Defs.Pos
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Change of variables along the HPI trajectory map -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

noncomputable section

private theorem hpiTrajectoryJacobian_mapScaleRight {E : Type*} [NormedAddCommGroup E]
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

private def hpiTrajectoryJacobian_scaleRightEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    (a : ℝ) (ha : a ≠ 0) : E × E ≃ᵐ E × E :=
  (MeasurableEquiv.refl E).prodCongr
    ((Homeomorph.smul (Units.mk0 a ha)).toMeasurableEquiv)

private theorem hpiTrajectoryJacobian_scaleRightEquiv_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [OpensMeasurableSpace E] (a : ℝ) (ha : a ≠ 0) (x y : E) :
    hpiTrajectoryJacobian_scaleRightEquiv a ha (x, y) = (x, a • y) := rfl

private def hpiTrajectoryJacobian_addProdEquiv {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] : E × E ≃ᵐ E × E :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.shearAddRight E).trans MeasurableEquiv.prodComm)

private theorem hpiTrajectoryJacobian_addProdEquiv_apply {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] (x y : E) :
    hpiTrajectoryJacobian_addProdEquiv (E := E) (x, y) = (x + y, y) := by
  simp [hpiTrajectoryJacobian_addProdEquiv, MeasurableEquiv.shearAddRight,
    MeasurableEquiv.prodComm, Equiv.prodShear_apply]
  abel_nf

private def hpiTrajectoryJacobian_shearFirstEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] (c : ℝ) :
    E × E ≃ᵐ E × E := by
  classical
  exact if hc : c = 0 then MeasurableEquiv.refl (E × E) else
    ((hpiTrajectoryJacobian_scaleRightEquiv c hc).trans
      (hpiTrajectoryJacobian_addProdEquiv (E := E))).trans
        (hpiTrajectoryJacobian_scaleRightEquiv c⁻¹ (inv_ne_zero hc))

private theorem hpiTrajectoryJacobian_shearFirstEquiv_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    (c : ℝ) (z : E × E) :
    hpiTrajectoryJacobian_shearFirstEquiv c z = (z.1 + c • z.2, z.2) := by
  by_cases hc : c = 0
  · subst c
    simp [hpiTrajectoryJacobian_shearFirstEquiv]
  · simp only [hpiTrajectoryJacobian_shearFirstEquiv, dite_eq_right hc]
    change hpiTrajectoryJacobian_scaleRightEquiv c⁻¹ (inv_ne_zero hc)
      (hpiTrajectoryJacobian_addProdEquiv
        (hpiTrajectoryJacobian_scaleRightEquiv c hc z)) = _
    rw [hpiTrajectoryJacobian_scaleRightEquiv_apply,
      hpiTrajectoryJacobian_addProdEquiv_apply,
      hpiTrajectoryJacobian_scaleRightEquiv_apply]
    simp [smul_smul, hc]

private theorem hpiTrajectoryJacobian_shearFirstMeasurePreserving {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableAdd₂ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] [Measure.IsAddRightInvariant μ]
    [SFinite μ] (c : ℝ) :
    MeasurePreserving (fun z : E × E => (z.1 + c • z.2, z.2))
      (μ.prod μ) (μ.prod μ) := by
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
    exact hpiTrajectoryJacobian_mapScaleRight μ c hc
  have h₂ : MeasurePreserving f₂ (μ.prod μ) (μ.prod μ) := by
    change MeasurePreserving (fun z : E × E => (z.1 + z.2, z.2))
      (μ.prod μ) (μ.prod μ)
    exact measurePreserving_add_prod μ μ
  have h₃ : Measure.map f₃ (μ.prod μ) =
      ENNReal.ofReal |((c⁻¹) ^ Module.finrank ℝ E)⁻¹| • (μ.prod μ) := by
    exact hpiTrajectoryJacobian_mapScaleRight μ c⁻¹ (inv_ne_zero hc)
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

private def hpiTrajectoryJacobian_shearSecondEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] (c : ℝ) :
    E × E ≃ᵐ E × E :=
  MeasurableEquiv.prodComm.trans
    ((hpiTrajectoryJacobian_shearFirstEquiv c).trans MeasurableEquiv.prodComm)

private theorem hpiTrajectoryJacobian_shearSecondEquiv_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    (c : ℝ) (z : E × E) :
    hpiTrajectoryJacobian_shearSecondEquiv c z = (z.1, z.2 + c • z.1) := by
  change Prod.swap (hpiTrajectoryJacobian_shearFirstEquiv c (Prod.swap z)) = _
  rw [hpiTrajectoryJacobian_shearFirstEquiv_apply]
  simp [Prod.swap]

private theorem hpiTrajectoryJacobian_shearSecondMeasurePreserving {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableAdd₂ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] [Measure.IsAddRightInvariant μ]
    [SFinite μ] (c : ℝ) :
    MeasurePreserving (fun z : E × E => (z.1, z.2 + c • z.1))
      (μ.prod μ) (μ.prod μ) := by
  have hSwap : MeasurePreserving (Prod.swap : E × E → E × E)
      (μ.prod μ) (μ.prod μ) := by
    exact Measure.measurePreserving_swap
  have hShear : MeasurePreserving (hpiTrajectoryJacobian_shearFirstEquiv c)
      (μ.prod μ) (μ.prod μ) := by
    have hEq : (hpiTrajectoryJacobian_shearFirstEquiv c : E × E → E × E) =
        fun z => (z.1 + c • z.2, z.2) := by
      funext z
      exact hpiTrajectoryJacobian_shearFirstEquiv_apply c z
    rw [hEq]
    exact hpiTrajectoryJacobian_shearFirstMeasurePreserving μ c
  have hEq : (hpiTrajectoryJacobian_shearSecondEquiv c : E × E → E × E) =
      Prod.swap ∘ (hpiTrajectoryJacobian_shearFirstEquiv c : E × E → E × E) ∘ Prod.swap := by
    rfl
  have hEqFun : (fun z : E × E => (z.1, z.2 + c • z.1)) =
      Prod.swap ∘ (hpiTrajectoryJacobian_shearFirstEquiv c : E × E → E × E) ∘ Prod.swap := by
    funext z
    rw [← hpiTrajectoryJacobian_shearSecondEquiv_apply c z]
    exact congrFun hEq z
  rw [hEqFun]
  exact hSwap.comp (hShear.comp hSwap)

private def hpiTrajectoryJacobian_shiftSecondEquiv {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    (c : E) : E × E ≃ᵐ E × E :=
  (MeasurableEquiv.refl E).prodCongr (Homeomorph.addRight c).toMeasurableEquiv

private theorem hpiTrajectoryJacobian_shiftSecondEquiv_apply {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    (c x y : E) : hpiTrajectoryJacobian_shiftSecondEquiv c (x, y) = (x, y + c) := rfl

private theorem hpiTrajectoryJacobian_shiftSecondMeasurePreserving {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] [SFinite μ] (c : E) :
    MeasurePreserving (hpiTrajectoryJacobian_shiftSecondEquiv c) (μ.prod μ) (μ.prod μ) := by
  have hshift : MeasurePreserving (fun x : E => x + c) μ μ := by
    constructor
    · fun_prop
    · simpa [add_comm] using
        (Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) c)
  have hprod := MeasurePreserving.prod (MeasurePreserving.id μ) hshift
  change MeasurePreserving (Prod.map id (fun x : E => x + c)) (μ.prod μ) (μ.prod μ)
  exact hprod

private def hpiTrajectoryJacobian_equiv {d : ℕ} (ε gap τ : ℝ)
    (hε : 0 < ε) (hgap : 0 < gap) (x : GKEK.Pos d) :
    GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d := by
  let eε : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_scaleRightEquiv (E := GKEK.Pos d) ε hε.ne'
  let eS : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_shearSecondEquiv (E := GKEK.Pos d) (-1)
  let eX : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_shiftSecondEquiv (E := GKEK.Pos d) x
  let eT : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_shearFirstEquiv (E := GKEK.Pos d) τ
  let eg : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_scaleRightEquiv (E := GKEK.Pos d) gap⁻¹ (inv_ne_zero hgap.ne')
  exact (((eε.trans eS).trans eX).trans eT).trans eg

private theorem hpiTrajectoryJacobian_equiv_apply {d : ℕ} (ε gap τ : ℝ)
    (hε : 0 < ε) (hgap : 0 < gap) (x y w : GKEK.Pos d) :
    hpiTrajectoryJacobian_equiv ε gap τ hε hgap x (y, w) =
      (y + τ • (x + ε • w - y), gap⁻¹ • (x + ε • w - y)) := by
  change (((((hpiTrajectoryJacobian_scaleRightEquiv (E := GKEK.Pos d) ε hε.ne').trans
      (hpiTrajectoryJacobian_shearSecondEquiv (E := GKEK.Pos d) (-1))).trans
      (hpiTrajectoryJacobian_shiftSecondEquiv (E := GKEK.Pos d) x)).trans
      (hpiTrajectoryJacobian_shearFirstEquiv (E := GKEK.Pos d) τ)).trans
      (hpiTrajectoryJacobian_scaleRightEquiv (E := GKEK.Pos d) gap⁻¹
        (inv_ne_zero hgap.ne'))) (y, w) = _
  simp only [MeasurableEquiv.trans_apply,
    hpiTrajectoryJacobian_scaleRightEquiv_apply,
    hpiTrajectoryJacobian_shearSecondEquiv_apply,
    hpiTrajectoryJacobian_shiftSecondEquiv_apply,
    hpiTrajectoryJacobian_shearFirstEquiv_apply]
  apply Prod.ext
  · simp only [sub_eq_add_neg, smul_add, smul_smul, neg_one_smul]
    abel_nf
  · simp only [sub_eq_add_neg, smul_add, smul_smul, neg_one_smul]
    abel_nf

private theorem hpiTrajectoryJacobian_equiv_map {d : ℕ} (ε gap τ : ℝ)
    (hε : 0 < ε) (hgap : 0 < gap) (x : GKEK.Pos d) :
    Measure.map (hpiTrajectoryJacobian_equiv ε gap τ hε hgap x)
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) =
      ENNReal.ofReal (gap ^ d * (ε ^ d)⁻¹) • volume := by
  let μ : Measure (GKEK.Pos d) := volume
  let m : Measure (GKEK.Pos d × GKEK.Pos d) := μ.prod μ
  let eε : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_scaleRightEquiv ε hε.ne'
  let eS : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_shearSecondEquiv (-1)
  let eX : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_shiftSecondEquiv x
  let eT : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_shearFirstEquiv τ
  let eg : GKEK.Pos d × GKEK.Pos d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    hpiTrajectoryJacobian_scaleRightEquiv gap⁻¹ (inv_ne_zero hgap.ne')
  have hfin : Module.finrank ℝ (GKEK.Pos d) = d := by simp [GKEK.Pos]
  have hεmap : Measure.map eε m = ENNReal.ofReal ((ε ^ d)⁻¹) • m := by
    have h := hpiTrajectoryJacobian_mapScaleRight μ ε hε.ne'
    have he : (eε : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d) =
        fun z => (z.1, ε • z.2) := by
      funext z
      exact hpiTrajectoryJacobian_scaleRightEquiv_apply ε hε.ne' z.1 z.2
    rw [he]
    simpa [m, μ, hfin, abs_of_pos (inv_pos.mpr (pow_pos hε _))] using h
  have hgapmap : Measure.map eg m = ENNReal.ofReal (gap ^ d) • m := by
    have h := hpiTrajectoryJacobian_mapScaleRight μ gap⁻¹ (inv_ne_zero hgap.ne')
    have hpow : ((gap⁻¹) ^ d)⁻¹ = gap ^ d := by rw [inv_pow, inv_inv]
    have he : (eg : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d) =
        fun z => (z.1, gap⁻¹ • z.2) := by
      funext z
      exact hpiTrajectoryJacobian_scaleRightEquiv_apply gap⁻¹ (inv_ne_zero hgap.ne') z.1 z.2
    rw [he]
    simpa [m, μ, hfin, hpow, abs_of_pos (pow_pos hgap _)] using h
  have hshear : MeasurePreserving eS m m := by
    have h := hpiTrajectoryJacobian_shearSecondMeasurePreserving μ (-1)
    have hEq : (eS : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d) =
        fun z => (z.1, z.2 + (-1 : ℝ) • z.1) := by
      funext z
      exact hpiTrajectoryJacobian_shearSecondEquiv_apply (-1) z
    rw [← hEq] at h
    simpa [m, μ] using h
  have hshift : MeasurePreserving eX m m := by
    have h := hpiTrajectoryJacobian_shiftSecondMeasurePreserving μ x
    simpa [eX, m, μ] using h
  have htime : MeasurePreserving eT m m := by
    have h := hpiTrajectoryJacobian_shearFirstMeasurePreserving μ τ
    have hEq : (eT : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d) =
        fun z => (z.1 + τ • z.2, z.2) := by
      funext z
      exact hpiTrajectoryJacobian_shearFirstEquiv_apply τ z
    rw [← hEq] at h
    simpa [m, μ] using h
  have hmid : MeasurePreserving ((eS.trans eX).trans eT) m m := by
    exact htime.comp (hshift.comp hshear)
  have heq : (hpiTrajectoryJacobian_equiv ε gap τ hε hgap x :
      GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d) =
      (eg ∘ ((eS.trans eX).trans eT)) ∘ eε := by
    funext z
    simp [hpiTrajectoryJacobian_equiv, eε, eS, eX, eT, eg]
  rw [Measure.volume_eq_prod (GKEK.Pos d) (GKEK.Pos d)]
  calc
    Measure.map (hpiTrajectoryJacobian_equiv ε gap τ hε hgap x) m =
        Measure.map eg (Measure.map ((eS.trans eX).trans eT) (Measure.map eε m)) := by
      rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map eg (Measure.map ((eS.trans eX).trans eT)
        (ENNReal.ofReal ((ε ^ d)⁻¹) • m)) := by rw [hεmap]
    _ = Measure.map eg (ENNReal.ofReal ((ε ^ d)⁻¹) •
        Measure.map ((eS.trans eX).trans eT) m) := by
      rw [Measure.map_smul (μ := m) (f := (eS.trans eX).trans eT) _ (by fun_prop)]
    _ = Measure.map eg (ENNReal.ofReal ((ε ^ d)⁻¹) • m) := by rw [hmid.map_eq]
    _ = ENNReal.ofReal ((ε ^ d)⁻¹) • Measure.map eg m := by
      rw [Measure.map_smul (μ := m) (f := eg) _ (by fun_prop)]
    _ = ENNReal.ofReal (gap ^ d * (ε ^ d)⁻¹) • m := by
      rw [hgapmap, smul_smul]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hε _).le)]
      congr 1
      ring_nf
    _ = _ := by
      simp [m, μ]

private theorem hpiTrajectoryJacobian_inversePoint {d : ℕ} (ε gap τ : ℝ)
    (hε : 0 < ε) (hgap : 0 < gap) (x : GKEK.Pos d)
    (YW : GKEK.Pos d × GKEK.Pos d) :
    hpiTrajectoryJacobian_equiv ε gap τ hε hgap x
      (YW.1 - (τ * gap) • YW.2,
        ε⁻¹ • (YW.1 - x + ((1 - τ) * gap) • YW.2)) = YW := by
  rw [hpiTrajectoryJacobian_equiv_apply]
  apply Prod.ext
  · ext i
    simp [smul_eq_mul]
    field_simp
    ring
  · ext i
    simp [smul_eq_mul]
    field_simp
    ring

private theorem hpiTrajectoryJacobian_image {d : ℕ} (ε gap τ : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hgap : 1 ≤ gap)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : GKEK.Pos d)
    (hx : x ∈ Metric.ball 0 1) :
    hpiTrajectoryJacobian_equiv ε gap τ hε
      (lt_of_lt_of_le (by norm_num) hgap) x ''
        (Metric.ball 0 1 ×ˢ Metric.ball 0 1) =
      {YW : GKEK.Pos d × GKEK.Pos d |
        YW.1 ∈ Metric.ball 0 2 ∧ YW.2 ∈ Metric.ball 0 3 ∧
          YW.1 - (τ * gap) • YW.2 ∈ Metric.ball 0 1 ∧
          ε⁻¹ • (YW.1 - x + ((1 - τ) * gap) • YW.2) ∈ Metric.ball 0 1} := by
  have hgap : 0 < gap := lt_of_lt_of_le (by norm_num) hgap
  have hxnorm : ‖x‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_left] using hx
  let e := hpiTrajectoryJacobian_equiv ε gap τ hε hgap x
  have he : (e : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d) =
      fun yw => let X := x + ε • yw.2
        (yw.1 + τ • (X - yw.1), gap⁻¹ • (X - yw.1)) := by
    funext yw
    rcases yw with ⟨y, w⟩
    simp [e, hpiTrajectoryJacobian_equiv_apply]
  have hInverse (YW : GKEK.Pos d × GKEK.Pos d) :
      e (YW.1 - (τ * gap) • YW.2,
        ε⁻¹ • (YW.1 - x + ((1 - τ) * gap) • YW.2)) = YW := by
    simpa [e] using hpiTrajectoryJacobian_inversePoint ε gap τ hε hgap x YW
  change e '' (Metric.ball 0 1 ×ˢ Metric.ball 0 1) = _
  ext YW
  constructor
  · rintro ⟨yw, hyw, rfl⟩
    rcases hyw with ⟨hy, hw⟩
    have hynorm : ‖yw.1‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_left] using hy
    have hwnorm : ‖yw.2‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_left] using hw
    have hεw : ‖ε • yw.2‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      nlinarith [mul_pos hε (sub_pos.mpr hwnorm)]
    let X : GKEK.Pos d := x + ε • yw.2
    have hXnorm : ‖X‖ < 2 := by
      dsimp [X]
      calc
        ‖x + ε • yw.2‖ ≤ ‖x‖ + ‖ε • yw.2‖ := norm_add_le _ _
        _ < 2 := by linarith
    have hτ0 : 0 ≤ τ := hτ.1
    have hτ1 : τ ≤ 1 := hτ.2
    have hcoeff0 : 0 ≤ 1 - τ := by linarith
    have hconv : yw.1 + τ • (X - yw.1) = (1 - τ) • yw.1 + τ • X := by
      module
    have hconvNorm : ‖yw.1 + τ • (X - yw.1)‖ < 2 := by
      rw [hconv]
      calc
        ‖(1 - τ) • yw.1 + τ • X‖ ≤
            ‖(1 - τ) • yw.1‖ + ‖τ • X‖ := norm_add_le _ _
        _ = (1 - τ) * ‖yw.1‖ + τ * ‖X‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff0,
            Real.norm_eq_abs, abs_of_nonneg hτ0]
        _ ≤ max ‖yw.1‖ ‖X‖ := by
          have h₁ := mul_nonneg hcoeff0 (sub_nonneg.mpr (le_max_left ‖yw.1‖ ‖X‖))
          have h₂ := mul_nonneg hτ0 (sub_nonneg.mpr (le_max_right ‖yw.1‖ ‖X‖))
          nlinarith
        _ < 2 := max_lt_iff.mpr ⟨by linarith, hXnorm⟩
    have hfirstNorm : ‖(e (yw.1, yw.2)).1‖ < 2 := by
      rw [he]
      simpa [X] using hconvNorm
    have hgapinv0 : 0 ≤ gap⁻¹ := inv_nonneg.mpr hgap.le
    have hgapinv1 : gap⁻¹ ≤ 1 := by
      have hinv : gap⁻¹ * gap = 1 := inv_mul_cancel₀ hgap.ne'
      have hprod : 0 ≤ (gap - 1) * gap⁻¹ := mul_nonneg (by linarith) hgapinv0
      nlinarith
    have hseg : ‖X - yw.1‖ < 3 := by
      calc
        ‖X - yw.1‖ ≤ ‖X‖ + ‖yw.1‖ := norm_sub_le _ _
        _ < 3 := by linarith
    have hgapseg : ‖gap⁻¹ • (X - yw.1)‖ < 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgapinv0]
      nlinarith [norm_nonneg (X - yw.1), hseg]
    have hsecondNorm : ‖(e (yw.1, yw.2)).2‖ < 3 := by
      rw [he]
      simpa [X] using hgapseg
    have hS := hInverse (e (yw.1, yw.2))
    have hS' : (e (yw.1, yw.2)).1 - (τ * gap) • (e (yw.1, yw.2)).2 = yw.1 ∧
        ε⁻¹ • ((e (yw.1, yw.2)).1 - x + ((1 - τ) * gap) •
          (e (yw.1, yw.2)).2) = yw.2 := by
      have hinj := e.injective hS
      simpa only [he] using Prod.mk.inj hinj
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Metric.mem_ball, dist_zero_left] using hfirstNorm
    · simpa [Metric.mem_ball, dist_zero_left] using hsecondNorm
    · simpa [Metric.mem_ball, dist_zero_left, hS'.1] using hy
    · simpa [Metric.mem_ball, dist_zero_left, hS'.2] using hw
  · rintro ⟨hY1, hY2, hy, hw⟩
    refine ⟨(YW.1 - (τ * gap) • YW.2,
      ε⁻¹ • (YW.1 - x + ((1 - τ) * gap) • YW.2)), ?_, ?_⟩
    · exact ⟨hy, hw⟩
    · exact hInverse YW

/-- A step in the proof of the kinetic Poincaré inequality with error. The affine trajectory map
sends the unit pair of balls onto its inverse-coordinate domain and pushes Lebesgue measure forward
with density `gap^d * (ε^d)⁻¹`. -/
theorem hpi_integral_trajectory_change {d : ℕ} (ε gap τ : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hgap : 1 ≤ gap)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : GKEK.Pos d)
    (hx : x ∈ Metric.ball 0 1)
    (H : (GKEK.Pos d) × (GKEK.Pos d) → ℝ) :
    let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
    let T : (GKEK.Pos d) × (GKEK.Pos d) → (GKEK.Pos d) × (GKEK.Pos d) :=
      fun yw => let X := x + ε • yw.2
        (yw.1 + τ • (X - yw.1), gap⁻¹ • (X - yw.1))
    let D : Set ((GKEK.Pos d) × (GKEK.Pos d)) :=
      {YW | YW.1 ∈ Metric.ball 0 2 ∧ YW.2 ∈ Metric.ball 0 3 ∧
        YW.1 - (τ * gap) • YW.2 ∈ B₁ ∧
        ε⁻¹ • (YW.1 - x + ((1 - τ) * gap) • YW.2) ∈ B₁}
    IntegrableOn H D volume →
      IntegrableOn (H ∘ T) (B₁ ×ˢ B₁) volume ∧
        (∫ yw in B₁ ×ˢ B₁, H (T yw) ∂volume) =
          gap ^ d * (ε ^ d)⁻¹ * ∫ YW in D, H YW ∂volume := by
  let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
  let T : (GKEK.Pos d) × (GKEK.Pos d) → (GKEK.Pos d) × (GKEK.Pos d) :=
    fun yw => let X := x + ε • yw.2
      (yw.1 + τ • (X - yw.1), gap⁻¹ • (X - yw.1))
  let D : Set ((GKEK.Pos d) × (GKEK.Pos d)) :=
    {YW | YW.1 ∈ Metric.ball 0 2 ∧ YW.2 ∈ Metric.ball 0 3 ∧
      YW.1 - (τ * gap) • YW.2 ∈ B₁ ∧
      ε⁻¹ • (YW.1 - x + ((1 - τ) * gap) • YW.2) ∈ B₁}
  change IntegrableOn H D volume →
    IntegrableOn (H ∘ T) (B₁ ×ˢ B₁) volume ∧
      (∫ yw in B₁ ×ˢ B₁, H (T yw) ∂volume) =
        gap ^ d * (ε ^ d)⁻¹ * ∫ YW in D, H YW ∂volume
  intro hHD
  have hgap0 : 0 < gap := lt_of_lt_of_le (by norm_num) hgap
  let e := hpiTrajectoryJacobian_equiv ε gap τ hε hgap0 x
  have he : (e : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d) = T := by
    funext yw
    rcases yw with ⟨y, w⟩
    simp [T, e, hpiTrajectoryJacobian_equiv_apply]
  have hImage : e '' (B₁ ×ˢ B₁) = D := by
    simpa [B₁, D] using hpiTrajectoryJacobian_image ε gap τ hε hε1 hgap hτ x hx
  have hMap := hpiTrajectoryJacobian_equiv_map ε gap τ hε hgap0 x
  have hc : 0 < gap ^ d * (ε ^ d)⁻¹ :=
    mul_pos (pow_pos hgap0 _) (inv_pos.mpr (pow_pos hε _))
  have hMapRestrict :
      Measure.map e (volume.restrict (B₁ ×ˢ B₁)) =
        ENNReal.ofReal (gap ^ d * (ε ^ d)⁻¹) • (volume.restrict D) := by
    have hrestrict : Measure.map e (volume.restrict (B₁ ×ˢ B₁)) =
        (Measure.map e volume).restrict (e '' (B₁ ×ˢ B₁)) := by
      symm
      rw [e.measurableEmbedding.restrict_map]
      simp
    rw [hrestrict, hMap, hImage, Measure.restrict_smul]
  have hHDmap : IntegrableOn H D (Measure.map e volume) := by
    change Integrable H ((Measure.map e volume).restrict D)
    rw [hMap, Measure.restrict_smul]
    exact (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hc)
      ENNReal.ofReal_ne_top).2 hHD
  have hComp : IntegrableOn (H ∘ e) (e ⁻¹' D) volume :=
    e.measurableEmbedding.integrableOn_map_iff.mp hHDmap
  have hPreimage : e ⁻¹' D = B₁ ×ˢ B₁ := by
    ext yw
    constructor
    · intro hyw
      have hyw' : e yw ∈ e '' (B₁ ×ˢ B₁) := by rw [hImage]; exact hyw
      rcases hyw' with ⟨yw', hywB, hEq⟩
      have hywEq : yw' = yw := e.injective hEq
      simpa [hywEq] using hywB
    · intro hyw
      change e yw ∈ D
      rw [← hImage]
      exact ⟨yw, hyw, rfl⟩
  have hCompB : IntegrableOn (H ∘ e) (B₁ ×ˢ B₁) volume := by
    simpa [hPreimage] using hComp
  have hIntegral :
      (∫ yw in B₁ ×ˢ B₁, H (e yw) ∂volume) =
        gap ^ d * (ε ^ d)⁻¹ * ∫ YW in D, H YW ∂volume := by
    calc
      (∫ yw in B₁ ×ˢ B₁, H (e yw) ∂volume) =
          ∫ YW, H YW ∂Measure.map e (volume.restrict (B₁ ×ˢ B₁)) := by
        symm
        exact e.measurableEmbedding.integral_map H
      _ = ∫ YW, H YW ∂
          (ENNReal.ofReal (gap ^ d * (ε ^ d)⁻¹) • (volume.restrict D)) := by
        rw [hMapRestrict]
      _ = gap ^ d * (ε ^ d)⁻¹ * ∫ YW in D, H YW ∂volume := by
        rw [integral_smul_measure]
        simp [ENNReal.toReal_ofReal (le_of_lt hc), smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact hCompB
  · rw [← he]
    exact hIntegral

end

end GKEK.Internal.Regularity


