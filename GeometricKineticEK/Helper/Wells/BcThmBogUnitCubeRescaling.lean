/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.BcThmBogUnitCubeRescaling.CubeClosure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rescaling of the Bogovskii operator on a cube
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace GKEK.Internal.Wells

private def bcBogEdgeMap {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) : GKEK.Pos d → GKEK.Pos d :=
  fun X => c + E (ℓ • X)

private theorem bcBogEdgeMap_symm {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (X : GKEK.Pos d) :
    E.symm (bcBogEdgeMap c ℓ E X - c) = ℓ • X := by
  simp [bcBogEdgeMap]

private theorem bcBogEdgeMap_mem_cube {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (X : GKEK.Pos d) :
    bcBogEdgeMap c ℓ E X ∈ {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} ↔
      X ∈ {x | ∀ i : Fin d, |x i| < 1 / 2} := by
  simp only [Set.mem_ofPred_eq, bcBogEdgeMap_symm]
  change (∀ i : Fin d, |ℓ * X.ofLp i| < ℓ / 2) ↔
    ∀ i : Fin d, |X i| < 1 / 2
  constructor
  · intro h i
    change (∀ j : Fin d, |ℓ * X.ofLp j| < ℓ / 2) at h
    have hi := h i
    rw [abs_mul, abs_of_pos hℓ] at hi
    have hmul : ℓ * |X i| < ℓ * (1 / 2 : ℝ) := by
      simpa [div_eq_mul_inv] using hi
    exact (mul_lt_mul_iff_of_pos_left hℓ).mp hmul
  · intro h i
    have hi := h i
    have hmul : ℓ * |X i| < ℓ * (1 / 2 : ℝ) :=
      (mul_lt_mul_iff_of_pos_left hℓ).mpr hi
    simpa [abs_mul, abs_of_pos hℓ, div_eq_mul_inv] using hmul

private theorem bcBogEdgeMap_sub {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (X Y : GKEK.Pos d) :
    E.symm (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y) = ℓ • (X - Y) := by
  simp [bcBogEdgeMap, map_sub]
  module

private theorem bcBogEdgeMap_segment {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (X Y : GKEK.Pos d) (t : ℝ) :
    bcBogEdgeMap c ℓ E Y + t⁻¹ •
        (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y) =
      bcBogEdgeMap c ℓ E (Y + t⁻¹ • (X - Y)) := by
  simp only [bcBogEdgeMap, map_sub, map_smul, map_add]
  module

private theorem bcBogEdgeMap_image_cube {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    bcBogEdgeMap c ℓ E '' {x | ∀ i : Fin d, |x i| < 1 / 2} =
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} := by
  ext x
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (bcBogEdgeMap_mem_cube c ℓ hℓ E X).2 hX
  · intro hx
    let X : GKEK.Pos d := ℓ⁻¹ • E.symm (x - c)
    have hX : X ∈ {x | ∀ i : Fin d, |x i| < 1 / 2} := by
      intro i
      dsimp [X]
      have hi := hx i
      have hscaled : |ℓ⁻¹ * (E.symm (x - c)) i| < 1 / 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hℓ)]
        calc
          ℓ⁻¹ * |(E.symm (x - c)) i| = |(E.symm (x - c)) i| / ℓ := by
            rw [div_eq_mul_inv]
            ring
          _ < 1 / 2 := (div_lt_iff₀ hℓ).2 (by nlinarith [hi])
      simpa [smul_eq_mul] using hscaled
    refine ⟨X, hX, ?_⟩
    change c + E (ℓ • (ℓ⁻¹ • E.symm (x - c))) = x
    calc
      c + E (ℓ • (ℓ⁻¹ • E.symm (x - c))) =
          c + ℓ • E (ℓ⁻¹ • E.symm (x - c)) := by rw [map_smul]
      _ = c + ℓ • (ℓ⁻¹ • (x - c)) := by rw [map_smul, E.apply_symm_apply]
      _ = c + (ℓ * ℓ⁻¹) • (x - c) := by rw [smul_smul]
      _ = x := by rw [mul_inv_cancel₀ hℓ.ne', one_smul]; abel

private theorem bcBogEdgeMap_hasFDerivAt {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (X : GKEK.Pos d) :
    HasFDerivAt (bcBogEdgeMap c ℓ E) (ℓ • E.toContinuousLinearMap) X := by
  have hscale : HasFDerivAt (fun x : GKEK.Pos d => ℓ • x)
      (ℓ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) X :=
    (hasFDerivAt_id X).const_smul ℓ
  have hE : HasFDerivAt (fun x : GKEK.Pos d => E x) E.toContinuousLinearMap (ℓ • X) :=
    E.toContinuousLinearMap.hasFDerivAt
  have hcomp := hE.comp X hscale
  have hlin : E.toContinuousLinearMap.comp
      (ℓ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) = ℓ • E.toContinuousLinearMap := by
    ext x
    simp
  change HasFDerivAt (fun x => c + E (ℓ • x)) (ℓ • E.toContinuousLinearMap) X
  simpa [hlin, ContinuousLinearMap.comp_apply] using hcomp.const_add c

private theorem bcBogEdgeMap_det {d : ℕ} (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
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

private theorem bcBogEdgeMap_integral_map {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (g : GKEK.Pos d → V) :
    ∫ x in {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}, g x ∂volume =
      ℓ ^ d • ∫ X in {x | ∀ i : Fin d, |x i| < 1 / 2},
        g (bcBogEdgeMap c ℓ E X) ∂volume := by
  let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
  have hQopen : IsOpen Q₁ := by
    have hEq : Q₁ = ⋂ i : Fin d, {x : GKEK.Pos d | |x i| < 1 / 2} := by
      ext x
      simp [Q₁]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))))
        continuous_const
  have hQmeas : MeasurableSet Q₁ := hQopen.measurableSet
  have hderiv : ∀ X ∈ Q₁,
      HasFDerivWithinAt (bcBogEdgeMap c ℓ E) (ℓ • E.toContinuousLinearMap) Q₁ X := by
    intro X hX
    exact (bcBogEdgeMap_hasFDerivAt c ℓ E X).hasFDerivWithinAt
  have hinj : InjOn (bcBogEdgeMap c ℓ E) Q₁ := by
    intro x hx y hy hxy
    have hlin := congrArg (fun z => E.symm (z - c)) hxy
    have hsmul : ℓ • x = ℓ • y := by simpa [bcBogEdgeMap] using hlin
    apply_fun fun z : GKEK.Pos d => ℓ⁻¹ • z at hsmul
    simpa [smul_smul, hℓ.ne'] using hsmul
  rw [← bcBogEdgeMap_image_cube c ℓ hℓ E]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hQmeas hderiv hinj g]
  have hdet (X : GKEK.Pos d) : |(ℓ • E.toContinuousLinearMap).det| = ℓ ^ d :=
    bcBogEdgeMap_det ℓ hℓ E
  calc
    ∫ X in Q₁, |(ℓ • E.toContinuousLinearMap).det| • g (bcBogEdgeMap c ℓ E X) ∂volume =
        ∫ X in Q₁, ℓ ^ d • g (bcBogEdgeMap c ℓ E X) ∂volume := by
          apply integral_congr_ae
          filter_upwards with X
          rw [hdet X]
    _ = ℓ ^ d • ∫ X in Q₁, g (bcBogEdgeMap c ℓ E X) ∂volume := by
      rw [← integral_smul]

private theorem bcBogEdgeMap_lintegral {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (g : GKEK.Pos d → ℝ≥0∞)
    (hg : AEMeasurable (fun X => g (bcBogEdgeMap c ℓ E X))
      (volume.restrict {x | ∀ i : Fin d, |x i| < 1 / 2})) :
    ∫⁻ x in {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}, g x ∂volume =
      ENNReal.ofReal (ℓ ^ d) *
        ∫⁻ X in {x | ∀ i : Fin d, |x i| < 1 / 2},
          g (bcBogEdgeMap c ℓ E X) ∂volume := by
  let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
  have hQopen : IsOpen Q₁ := by
    have hEq : Q₁ = ⋂ i : Fin d, {x : GKEK.Pos d | |x i| < 1 / 2} := by
      ext x
      simp [Q₁]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))))
        continuous_const
  have hQmeas : MeasurableSet Q₁ := hQopen.measurableSet
  have hderiv : ∀ X ∈ Q₁,
      HasFDerivWithinAt (bcBogEdgeMap c ℓ E) (ℓ • E.toContinuousLinearMap) Q₁ X := by
    intro X hX
    exact (bcBogEdgeMap_hasFDerivAt c ℓ E X).hasFDerivWithinAt
  have hinj : InjOn (bcBogEdgeMap c ℓ E) Q₁ := by
    intro x hx y hy hxy
    have hlin := congrArg (fun z => E.symm (z - c)) hxy
    have hsmul : ℓ • x = ℓ • y := by simpa [bcBogEdgeMap] using hlin
    apply_fun fun z : GKEK.Pos d => ℓ⁻¹ • z at hsmul
    simpa [smul_smul, hℓ.ne'] using hsmul
  rw [← bcBogEdgeMap_image_cube c ℓ hℓ E]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQmeas hderiv hinj g]
  have hdet (X : GKEK.Pos d) :
      ENNReal.ofReal |(ℓ • E.toContinuousLinearMap).det| = ENNReal.ofReal (ℓ ^ d) :=
    congrArg ENNReal.ofReal (bcBogEdgeMap_det ℓ hℓ E)
  calc
    ∫⁻ X in Q₁, ENNReal.ofReal |(ℓ • E.toContinuousLinearMap).det| *
        g (bcBogEdgeMap c ℓ E X) ∂volume =
      ∫⁻ X in Q₁, ENNReal.ofReal (ℓ ^ d) * g (bcBogEdgeMap c ℓ E X) ∂volume := by
        apply lintegral_congr_ae
        filter_upwards with X
        rw [hdet X]
    _ = ENNReal.ofReal (ℓ ^ d) *
        ∫⁻ X in Q₁, g (bcBogEdgeMap c ℓ E X) ∂volume := by
          exact lintegral_const_mul'' (μ := volume.restrict Q₁)
            (ENNReal.ofReal (ℓ ^ d)) hg

private theorem bcBogEdgeMap_nullPreimage {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (A : Set (GKEK.Pos d)) (hA : MeasurableSet A)
    (hnull : volume.restrict {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} A = 0) :
    volume.restrict {x | ∀ i : Fin d, |x i| < 1 / 2}
      (bcBogEdgeMap c ℓ E ⁻¹' A) = 0 := by
  classical
  let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
  let Q : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  have hQ₁open : IsOpen Q₁ := by
    have hEq : Q₁ = ⋂ i : Fin d, {x : GKEK.Pos d | |x i| < 1 / 2} := by
      ext x
      simp [Q₁]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))))
        continuous_const
  have hQopen : IsOpen Q := by
    have hEq : Q = ⋂ i : Fin d,
        {x : GKEK.Pos d | |(E.symm (x - c)) i| < ℓ / 2} := by
      ext x
      simp [Q]
    rw [hEq]
    have hcoord : ∀ i : Fin d,
        Continuous (fun x : GKEK.Pos d => |(E.symm (x - c)) i|) := by
      intro i
      exact continuous_abs.comp
        ((continuous_apply i).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp
            (E.symm.continuous.comp (continuous_id.sub continuous_const))))
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hcoord i) continuous_const
  have hQ₁meas : MeasurableSet Q₁ := hQ₁open.measurableSet
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hcont : Continuous (bcBogEdgeMap c ℓ E) :=
    continuous_iff_continuousAt.mpr fun X => (bcBogEdgeMap_hasFDerivAt c ℓ E X).continuousAt
  have hpre : MeasurableSet (bcBogEdgeMap c ℓ E ⁻¹' A) := hA.preimage hcont.measurable
  have hchange := bcBogEdgeMap_lintegral c ℓ hℓ E
    (fun x => if x ∈ A then (1 : ℝ≥0∞) else 0)
    (measurable_const.indicator hpre).aemeasurable
  have hleft : ∫⁻ x in Q, (if x ∈ A then (1 : ℝ≥0∞) else 0) ∂volume =
      volume (Q ∩ A) := by
    rw [← lintegral_indicator hQmeas]
    have hfun : Q.indicator (fun x => if x ∈ A then (1 : ℝ≥0∞) else 0) =
        (Q ∩ A).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext x
      by_cases hxQ : x ∈ Q <;> by_cases hxA : x ∈ A <;> simp [hxQ, hxA]
    rw [hfun]
    simpa using (lintegral_indicator_const (μ := volume) (s := Q ∩ A)
      (hQmeas.inter hA) (1 : ℝ≥0∞))
  have hright : ∫⁻ X in Q₁,
      (if bcBogEdgeMap c ℓ E X ∈ A then (1 : ℝ≥0∞) else 0) ∂volume =
      volume (Q₁ ∩ bcBogEdgeMap c ℓ E ⁻¹' A) := by
    rw [← lintegral_indicator hQ₁meas]
    have hfun : Q₁.indicator
        (fun X => if bcBogEdgeMap c ℓ E X ∈ A then (1 : ℝ≥0∞) else 0) =
        (Q₁ ∩ bcBogEdgeMap c ℓ E ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext X
      by_cases hX : X ∈ Q₁ <;> by_cases hAX : bcBogEdgeMap c ℓ E X ∈ A <;>
        simp [hX, hAX]
    rw [hfun]
    simpa using (lintegral_indicator_const (μ := volume)
      (s := Q₁ ∩ bcBogEdgeMap c ℓ E ⁻¹' A) (hQ₁meas.inter hpre) (1 : ℝ≥0∞))
  rw [Measure.restrict_apply hA] at hnull
  have hQzero : volume (Q ∩ A) = 0 := by simpa [Q, Set.inter_comm] using hnull
  rw [hleft, hright, hQzero] at hchange
  have hscale : ENNReal.ofReal (ℓ ^ d) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hℓ _)).ne'
  have hprezero : volume (Q₁ ∩ bcBogEdgeMap c ℓ E ⁻¹' A) = 0 := by
    rcases mul_eq_zero.mp hchange.symm with hzero | hzero
    · exact (hscale hzero).elim
    · exact hzero
  rw [Measure.restrict_apply hpre]
  simpa only [Q₁, Set.inter_comm] using hprezero

private theorem bcBogEdgeMap_quasiMeasurePreserving {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    MeasureTheory.QuasiMeasurePreserving (bcBogEdgeMap c ℓ E)
      (volume.restrict {x | ∀ i : Fin d, |x i| < 1 / 2})
      (volume.restrict {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}) := by
  classical
  have hcont : Continuous (bcBogEdgeMap c ℓ E) :=
    continuous_iff_continuousAt.mpr fun X => (bcBogEdgeMap_hasFDerivAt c ℓ E X).continuousAt
  refine ⟨hcont.measurable.aemeasurable, ?_⟩
  apply MeasureTheory.Measure.AbsolutelyContinuous.mk
  intro A hA hnull
  rw [Measure.map_apply_of_aemeasurable hcont.measurable.aemeasurable hA]
  exact bcBogEdgeMap_nullPreimage c ℓ hℓ E A hA hnull

private def bcBogEdgeMapInv {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) : GKEK.Pos d → GKEK.Pos d :=
  fun x => ℓ⁻¹ • E.symm (x - c)

private theorem bcBogEdgeMapInv_map {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (x : GKEK.Pos d) :
    bcBogEdgeMap c ℓ E (bcBogEdgeMapInv c ℓ E x) = x := by
  simp only [bcBogEdgeMap, bcBogEdgeMapInv, map_smul, E.apply_symm_apply, smul_smul]
  rw [mul_inv_cancel₀ hℓ.ne', one_smul]
  abel

private theorem bcBogEdgeMap_mapInv {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (X : GKEK.Pos d) :
    bcBogEdgeMapInv c ℓ E (bcBogEdgeMap c ℓ E X) = X := by
  simp [bcBogEdgeMapInv, bcBogEdgeMap_symm, smul_smul, hℓ.ne']

private theorem bcBogEdgeMapInv_continuous {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    Continuous (bcBogEdgeMapInv c ℓ E) := by
  exact (continuous_const_smul (ℓ⁻¹ : ℝ)).comp
    (E.symm.continuous.comp (continuous_id.sub continuous_const))

private def bcBogEdgeHomeomorph {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    GKEK.Pos d ≃ₜ GKEK.Pos d :=
  { toEquiv :=
      { toFun := bcBogEdgeMap c ℓ E
        invFun := bcBogEdgeMapInv c ℓ E
        left_inv := bcBogEdgeMap_mapInv c ℓ hℓ E
        right_inv := bcBogEdgeMapInv_map c ℓ hℓ E }
    continuous_toFun := continuous_iff_continuousAt.mpr fun X =>
      (bcBogEdgeMap_hasFDerivAt c ℓ E X).continuousAt
    continuous_invFun := bcBogEdgeMapInv_continuous c ℓ E }

private theorem bcBogEdgeMap_integral_univ {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (g : GKEK.Pos d → V) :
    ∫ x, g x ∂volume = ℓ ^ d • ∫ X, g (bcBogEdgeMap c ℓ E X) ∂volume := by
  have himage : bcBogEdgeMap c ℓ E '' (Set.univ : Set (GKEK.Pos d)) = Set.univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨bcBogEdgeMapInv c ℓ E x, Set.mem_univ _,
        bcBogEdgeMapInv_map c ℓ hℓ E x⟩
  have hderiv : ∀ X ∈ (Set.univ : Set (GKEK.Pos d)),
      HasFDerivWithinAt (bcBogEdgeMap c ℓ E)
        (ℓ • E.toContinuousLinearMap) Set.univ X := by
    intro X _
    exact (bcBogEdgeMap_hasFDerivAt c ℓ E X).hasFDerivWithinAt
  have hinj : InjOn (bcBogEdgeMap c ℓ E) (Set.univ : Set (GKEK.Pos d)) := by
    intro x _ y _ hxy
    have hlin := congrArg (fun z => E.symm (z - c)) hxy
    have hsmul : ℓ • x = ℓ • y := by simpa [bcBogEdgeMap] using hlin
    apply_fun fun z : GKEK.Pos d => ℓ⁻¹ • z at hsmul
    simpa [smul_smul, hℓ.ne'] using hsmul
  have hdet (X : GKEK.Pos d) :
      |(ℓ • E.toContinuousLinearMap).det| = ℓ ^ d := bcBogEdgeMap_det ℓ hℓ E
  calc
    ∫ x, g x ∂volume = ∫ x in bcBogEdgeMap c ℓ E '' Set.univ, g x ∂volume := by
      rw [himage]
      simp
    _ = ∫ X in Set.univ,
        |(ℓ • E.toContinuousLinearMap).det| • g (bcBogEdgeMap c ℓ E X) ∂volume :=
      integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
        hderiv hinj g
    _ = ∫ X, ℓ ^ d • g (bcBogEdgeMap c ℓ E X) ∂volume := by
      rw [Measure.restrict_univ]
      apply integral_congr_ae
      filter_upwards with X
      rw [hdet X]
    _ = ℓ ^ d • ∫ X, g (bcBogEdgeMap c ℓ E X) ∂volume := by
      rw [← integral_smul]

private theorem bcBog_fderiv_edgeCoord {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (φ : GKEK.Pos d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (X : GKEK.Pos d) (j : Fin d) :
    fderiv ℝ (fun Y => φ (bcBogEdgeMap c ℓ E Y)) X (EuclideanSpace.single j 1) =
      ℓ * ∑ b : Fin d, (E (EuclideanSpace.single j 1)) b *
        fderiv ℝ φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1) := by
  have hcomp := fderiv_comp X
    (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable_one.differentiableAt
    ((bcBogEdgeMap_hasFDerivAt c ℓ E X).differentiableAt)
  have hrepr (v : GKEK.Pos d) :
      v = ∑ b : Fin d, v b • EuclideanSpace.single b (1 : ℝ) := by
    ext b
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_apply, Finset.sum_apply]
  have hdecomp := hrepr (E (EuclideanSpace.single j (1 : ℝ)))
  have hEdge := (bcBogEdgeMap_hasFDerivAt c ℓ E X).fderiv
  change fderiv ℝ (φ ∘ bcBogEdgeMap c ℓ E) X (EuclideanSpace.single j 1) = _
  calc
    _ = fderiv ℝ φ (bcBogEdgeMap c ℓ E X)
        ((ℓ • E.toContinuousLinearMap) (EuclideanSpace.single j 1)) := by
          rw [hcomp]
          simp only [ContinuousLinearMap.comp_apply, hEdge]
    _ = ℓ * ∑ b : Fin d, (E (EuclideanSpace.single j 1)) b *
          fderiv ℝ φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1) := by
          have hlin : fderiv ℝ φ (bcBogEdgeMap c ℓ E X)
              (E (EuclideanSpace.single j 1)) =
              ∑ b : Fin d, (E (EuclideanSpace.single j 1)) b *
                fderiv ℝ φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1) := by
            calc
              _ = fderiv ℝ φ (bcBogEdgeMap c ℓ E X)
                  (∑ b : Fin d, (E (EuclideanSpace.single j 1)) b •
                    EuclideanSpace.single b 1) :=
                congrArg (fderiv ℝ φ (bcBogEdgeMap c ℓ E X)) hdecomp
              _ = _ := by simp [map_sum, map_smul, smul_eq_mul]
          rw [smul_apply]
          rw [map_smul]
          simp only [smul_eq_mul]
          have hEapp : E.toContinuousLinearMap (EuclideanSpace.single j 1) =
              E (EuclideanSpace.single j 1) := rfl
          rw [hEapp, hlin, Finset.mul_sum]


private theorem bcBog_symm_coord {d : ℕ} (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (i : Fin d) (v : GKEK.Pos d) :
    (E.symm v) i = ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * v a := by
  calc
    (E.symm v) i = ⟪EuclideanSpace.single i (1 : ℝ), E.symm v⟫_ℝ := by
      rw [EuclideanSpace.inner_single_left]
      simp
    _ = ⟪E (EuclideanSpace.single i (1 : ℝ)), v⟫_ℝ := by
      rw [← E.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (E.symm v)]
      simp
    _ = ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * v a := by
      simp [PiLp.inner_apply, mul_comm]

private theorem bcBog_fderiv_edgeInvCoord {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : GKEK.Pos d)
    (j : Fin d) :
    fderiv ℝ (fun y => φ (bcBogEdgeMapInv c ℓ E y)) x
        (EuclideanSpace.single j 1) =
      ℓ⁻¹ * ∑ b : Fin d, (E (EuclideanSpace.single b 1)) j *
        fderiv ℝ φ (bcBogEdgeMapInv c ℓ E x) (EuclideanSpace.single b 1) := by
  let cInv : GKEK.Pos d := -(ℓ⁻¹ • E.symm c)
  have hInvMap : bcBogEdgeMapInv c ℓ E = bcBogEdgeMap cInv ℓ⁻¹ E.symm := by
    funext y
    simp only [bcBogEdgeMapInv, bcBogEdgeMap, map_smul, map_sub]
    rw [smul_sub]
    simp only [cInv]
    abel
  have hfun : (fun y => φ (bcBogEdgeMapInv c ℓ E y)) =
      (fun y => φ (bcBogEdgeMap cInv ℓ⁻¹ E.symm y)) := by
    funext y
    rw [hInvMap]
  have hbase := bcBog_fderiv_edgeCoord cInv ℓ⁻¹ E.symm φ hφ x j
  have hcoeff (b : Fin d) : (E.symm (EuclideanSpace.single j 1)) b =
      (E (EuclideanSpace.single b 1)) j := by
    rw [bcBog_symm_coord]
    simp [EuclideanSpace.single]
  rw [hfun]
  simpa only [hInvMap, hcoeff] using hbase


private theorem bcBog_E_coeff_orthogonal {d : ℕ}
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    (∀ i j : Fin d, ∑ a : Fin d,
      (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single j 1)) a =
        if i = j then 1 else 0) ∧
    (∀ a b : Fin d, ∑ i : Fin d,
      (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single i 1)) b =
        if a = b then 1 else 0) := by
  constructor
  · intro i j
    have hinner :
        ⟪E (EuclideanSpace.single i (1 : ℝ)), E (EuclideanSpace.single j 1)⟫_ℝ =
          ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
            (E (EuclideanSpace.single j 1)) a := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply', starRingEnd_apply, star_trivial]
    calc
      _ = ⟪E (EuclideanSpace.single i 1), E (EuclideanSpace.single j 1)⟫_ℝ :=
        hinner.symm
      _ = ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫_ℝ := by
        rw [E.inner_map_map]
      _ = if i = j then 1 else 0 := by
        simp [EuclideanSpace.inner_single_left]
  · intro a b
    have hcoord (i : Fin d) (a : Fin d) :
        (E.symm (EuclideanSpace.single a (1 : ℝ))) i =
          (E (EuclideanSpace.single i (1 : ℝ))) a := by
      rw [bcBog_symm_coord]
      simp [EuclideanSpace.single]
    have hinner :
        ⟪E.symm (EuclideanSpace.single a (1 : ℝ)),
          E.symm (EuclideanSpace.single b 1)⟫_ℝ =
        ∑ i : Fin d, (E.symm (EuclideanSpace.single a 1)) i *
          (E.symm (EuclideanSpace.single b 1)) i := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply', starRingEnd_apply, star_trivial]
    calc
      _ = ∑ i : Fin d, (E.symm (EuclideanSpace.single a 1)) i *
            (E.symm (EuclideanSpace.single b 1)) i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoord, hcoord]
      _ = ⟪E.symm (EuclideanSpace.single a 1),
            E.symm (EuclideanSpace.single b 1)⟫_ℝ := hinner.symm
      _ = ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b 1⟫_ℝ := by
        rw [E.symm.inner_map_map]
      _ = if a = b then 1 else 0 := by
        simp [EuclideanSpace.inner_single_left]

private theorem bcBog_E_coord {d : ℕ} (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (v : GKEK.Pos d) (a : Fin d) :
    (E v) a = ∑ i : Fin d, (E (EuclideanSpace.single i 1)) a * v i := by
  have hrepr : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_apply, Finset.sum_apply]
  calc
    (E v) a = (E (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ))) a := by
      exact congrArg (fun z : GKEK.Pos d => (E z) a) hrepr
    _ = ∑ i : Fin d, v i * (E (EuclideanSpace.single i 1)) a := by
      simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i : Fin d, (E (EuclideanSpace.single i 1)) a * v i := by
      apply Finset.sum_congr rfl
      intro i hi
      ring

private theorem bcBog_DW_recover {d : ℕ} (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (D : Fin d → Fin d → ℝ) (a b : Fin d) :
    D a b = ∑ i : Fin d, (E (EuclideanSpace.single i 1)) a *
      ∑ j : Fin d,
        (∑ a' : Fin d, (E (EuclideanSpace.single i 1)) a' *
          ∑ b' : Fin d, D a' b' * (E (EuclideanSpace.single j 1)) b') *
          (E (EuclideanSpace.single j 1)) b := by
  let M : Matrix (Fin d) (Fin d) ℝ :=
    fun a i => (E (EuclideanSpace.single i 1)) a
  let Dm : Matrix (Fin d) (Fin d) ℝ := fun a b => D a b
  let D₁ : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.transpose M * (Dm * M)
  have hMMt : M * Matrix.transpose M = 1 := by
    ext a b
    change (∑ i : Fin d, (E (EuclideanSpace.single i 1)) a *
      (E (EuclideanSpace.single i 1)) b) = _
    simpa [Matrix.one_apply] using (bcBog_E_coeff_orthogonal E).2 a b
  have hD₁ (i j : Fin d) : D₁ i j =
      ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, D a b * (E (EuclideanSpace.single j 1)) b := by
    change (∑ a : Fin d, M a i * ∑ b : Fin d, Dm a b * M b j) = _
    simp [M, Dm]
  have hconj : M * D₁ * Matrix.transpose M = fun a b => D a b := by
    change M * D₁ * Matrix.transpose M = Dm
    calc
      _ = (M * Matrix.transpose M) * Dm * (M * Matrix.transpose M) := by
        simp [D₁, Matrix.mul_assoc]
      _ = Dm := by rw [hMMt]; simp
  have hentry := congrArg (fun N : Matrix (Fin d) (Fin d) ℝ => N a b) hconj
  calc
    D a b = (M * D₁ * Matrix.transpose M) a b := by
      simpa [Dm] using hentry.symm
    _ = ∑ i : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ j : Fin d, D₁ i j * (E (EuclideanSpace.single j 1)) b := by
      change ∑ j : Fin d, (∑ i : Fin d, M a i * D₁ i j) * M b j = _
      calc
        _ = ∑ j : Fin d, ∑ i : Fin d, (M a i * D₁ i j) * M b j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact Finset.sum_mul Finset.univ _ _
        _ = ∑ i : Fin d, ∑ j : Fin d, (M a i * D₁ i j) * M b j := by
          exact Finset.sum_comm
        _ = ∑ i : Fin d, M a i * ∑ j : Fin d, D₁ i j * M b j := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            _ = ∑ j : Fin d, M a i * (D₁ i j * M b j) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = M a i * ∑ j : Fin d, D₁ i j * M b j := by
              rw [← Finset.mul_sum]
        _ = _ := by simp [M]
    _ = _ := by simp only [hD₁]

private theorem bcBog_test_fderiv_memLp {d : ℕ} (φ : GKEK.Pos d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (j : Fin d) :
    MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) 2 volume := by
  have hfderiv : ContDiff ℝ ∞ (fderiv ℝ φ) :=
    hφ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have hcont : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
    fun_prop
  exact hcont.memLp_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) _)

private def bcBogAmbientH1 {d : ℕ} (V : GKEK.Pos d → GKEK.Pos d)
    (DV : Fin d → Fin d → GKEK.Pos d → ℝ) : Prop :=
  (∀ i, MemLp (fun x => V x i) (2 : ℝ≥0∞) volume) ∧
  (∀ i j, MemLp (DV i j) (2 : ℝ≥0∞) volume) ∧
  (∀ i j (φ : GKEK.Pos d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, V x i * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
      -∫ x, DV i j x * φ x ∂volume)

private def bcBogMatrixLinearMap {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) :
    GKEK.Pos d →ₗ[ℝ] GKEK.Pos d := Matrix.toLpLin 2 2 D

private theorem bcBogMatrixLinearMap_single_apply {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (bcBogMatrixLinearMap D (EuclideanSpace.single j (1 : ℝ))) i = D i j := by
  change ((Matrix.toLpLin 2 2 D) (EuclideanSpace.single j (1 : ℝ))).ofLp i = _
  rw [Matrix.ofLp_toLpLin]
  simp [Matrix.toLin'_apply]

private theorem bcBog_frobenius_conjugation {d : ℕ}
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (D : Fin d → Fin d → ℝ) :
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
      ((∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, D a b * (E (EuclideanSpace.single j 1)) b) : ℝ) ^ 2) =
    Real.sqrt (∑ a : Fin d, ∑ b : Fin d, (D a b) ^ 2) := by
  classical
  let T := bcBogMatrixLinearMap (fun a b => D a b)
  let Tcont := T.toContinuousLinearMap
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  let B' := B.map E
  let C := E.symm.toLinearMap ∘ₗ T ∘ₗ E.toLinearMap
  have hcoord (i j : Fin d) :
      (∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, D a b * (E (EuclideanSpace.single j 1)) b : ℝ) =
        (C (EuclideanSpace.single j 1)) i := by
    have hcoord' :
        (∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
          ∑ b : Fin d, D a b * (E (EuclideanSpace.single j 1)) b : ℝ) =
          (E.symm (T (E (EuclideanSpace.single j 1)))) i := by
      rw [bcBog_symm_coord]
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
    simpa [C, LinearMap.comp_apply] using hcoord'
  have hrepr (x : GKEK.Pos d) :
      ‖x‖ ^ 2 = ∑ i : Fin d, ‖⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i hi
    simp [EuclideanSpace.inner_single_left]
  have hbasis : ∑ j : Fin d, ‖T (B' j)‖ ^ 2 =
      ∑ j : Fin d, ‖T (B j)‖ ^ 2 := by
    calc
      ∑ j : Fin d, ‖T (B' j)‖ ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d,
            ‖⟪Tcont.adjoint (EuclideanSpace.single i 1), B' j⟫_ℝ‖ ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hrepr]
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg (fun z : ℝ => ‖z‖ ^ 2)
          (Tcont.adjoint_inner_left (B' j) (EuclideanSpace.single i 1)).symm
      _ = ∑ i : Fin d, ‖Tcont.adjoint (EuclideanSpace.single i 1)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [B'] using B'.sum_sq_norm_inner_left
          (Tcont.adjoint (EuclideanSpace.single i 1))
      _ = ∑ i : Fin d, ∑ j : Fin d,
            ‖⟪Tcont.adjoint (EuclideanSpace.single i 1), B j⟫_ℝ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        symm
        exact B.sum_sq_norm_inner_left (Tcont.adjoint (EuclideanSpace.single i 1))
      _ = ∑ j : Fin d, ‖T (B j)‖ ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hrepr (T (B j))]
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg (fun z : ℝ => ‖z‖ ^ 2)
          (Tcont.adjoint_inner_left (B j) (EuclideanSpace.single i 1))
  have hconj : ∑ j : Fin d, ‖C (EuclideanSpace.single j 1)‖ ^ 2 =
      ∑ j : Fin d, ‖T (B j)‖ ^ 2 := by
    calc
      ∑ j : Fin d, ‖C (EuclideanSpace.single j 1)‖ ^ 2 =
          ∑ j : Fin d, ‖T (B' j)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [C, B', B, T, LinearMap.comp_apply, E.symm.norm_map,
          EuclideanSpace.basisFun_apply]
      _ = ∑ j : Fin d, ‖T (B j)‖ ^ 2 := hbasis
  have hleft :
      (∑ i : Fin d, ∑ j : Fin d,
        ((∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
          ∑ b : Fin d, D a b * (E (EuclideanSpace.single j 1)) b : ℝ) ^ 2)) =
        ∑ j : Fin d, ‖C (EuclideanSpace.single j 1)‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hcoord]
  have hright :
      (∑ a : Fin d, ∑ b : Fin d, (D a b) ^ 2) =
        ∑ j : Fin d, ‖T (B j)‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro a ha
    rw [EuclideanSpace.basisFun_apply]
    have hs : (T (EuclideanSpace.single j 1)) a = D a j :=
      bcBogMatrixLinearMap_single_apply (fun a b => D a b) a j
    rw [hs]
  rw [hleft, hconj, ← hright]

private theorem bcBog_unitCube_isOpen {d : ℕ} :
    IsOpen {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2} := by
  have hEq : {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2} =
      ⋂ i : Fin d, {x : GKEK.Pos d | |x i| < 1 / 2} := by
    ext x
    simp
  rw [hEq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))))
      continuous_const

private theorem bcBog_edgeCube_isOpen {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    IsOpen {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} := by
  have hEq : {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} =
      ⋂ i : Fin d, {x : GKEK.Pos d | |(E.symm (x - c)) i| < ℓ / 2} := by
    ext x
    simp
  rw [hEq]
  have hcoord : ∀ i : Fin d,
      Continuous (fun x : GKEK.Pos d => |(E.symm (x - c)) i|) := by
    intro i
    exact continuous_abs.comp
      ((continuous_apply i).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp
          (E.symm.continuous.comp (continuous_id.sub continuous_const))))
  exact isOpen_iInter_of_finite fun i => isOpen_lt (hcoord i) continuous_const

private noncomputable def bcBog_indicator {d : ℕ} (A : Set (GKEK.Pos d)) :
    GKEK.Pos d → ℝ≥0∞ := by
  classical
  exact A.indicator (fun _ => (1 : ℝ≥0∞))

private theorem bcBog_lintegral_indicator_inter {d : ℕ} (S A : Set (GKEK.Pos d))
    (hS : MeasurableSet S) (hA : MeasurableSet A) :
    ∫⁻ x in S, bcBog_indicator A x ∂volume = volume (S ∩ A) := by
  classical
  rw [← lintegral_indicator hS]
  have hfun : S.indicator (bcBog_indicator A) =
      (S ∩ A).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hxS : x ∈ S <;> by_cases hxA : x ∈ A <;>
      simp [bcBog_indicator, hxS, hxA]
  rw [hfun]
  simpa using (lintegral_indicator_const (μ := volume) (s := S ∩ A)
    (hS.inter hA) (1 : ℝ≥0∞))

private theorem bcBogEdgeMap_lintegral_univ {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (g : GKEK.Pos d → ℝ≥0∞)
    (hg : AEMeasurable (fun X => g (bcBogEdgeMap c ℓ E X)) volume) :
    ∫⁻ x, g x ∂volume = ENNReal.ofReal (ℓ ^ d) *
      ∫⁻ X, g (bcBogEdgeMap c ℓ E X) ∂volume := by
  have himage : bcBogEdgeMap c ℓ E '' (Set.univ : Set (GKEK.Pos d)) = Set.univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨bcBogEdgeMapInv c ℓ E x, Set.mem_univ _,
        bcBogEdgeMapInv_map c ℓ hℓ E x⟩
  have hderiv : ∀ X ∈ (Set.univ : Set (GKEK.Pos d)),
      HasFDerivWithinAt (bcBogEdgeMap c ℓ E)
        (ℓ • E.toContinuousLinearMap) Set.univ X := by
    intro X _
    exact (bcBogEdgeMap_hasFDerivAt c ℓ E X).hasFDerivWithinAt
  have hinj : InjOn (bcBogEdgeMap c ℓ E) (Set.univ : Set (GKEK.Pos d)) := by
    intro x _ y _ hxy
    have hlin := congrArg (fun z => E.symm (z - c)) hxy
    have hsmul : ℓ • x = ℓ • y := by simpa [bcBogEdgeMap] using hlin
    apply_fun fun z : GKEK.Pos d => ℓ⁻¹ • z at hsmul
    simpa [smul_smul, hℓ.ne'] using hsmul
  have hdet : ENNReal.ofReal |(ℓ • E.toContinuousLinearMap).det| =
      ENNReal.ofReal (ℓ ^ d) :=
    congrArg ENNReal.ofReal (bcBogEdgeMap_det ℓ hℓ E)
  calc
    ∫⁻ x, g x ∂volume = ∫⁻ x in bcBogEdgeMap c ℓ E '' Set.univ, g x ∂volume := by
      rw [himage]
      simp
    _ = ∫⁻ X in Set.univ,
        ENNReal.ofReal |(ℓ • E.toContinuousLinearMap).det| *
          g (bcBogEdgeMap c ℓ E X) ∂volume := by
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        MeasurableSet.univ hderiv hinj g
    _ = ∫⁻ X, ENNReal.ofReal (ℓ ^ d) *
          g (bcBogEdgeMap c ℓ E X) ∂volume := by
      rw [Measure.restrict_univ]
      apply lintegral_congr_ae
      filter_upwards with X
      rw [hdet]
    _ = ENNReal.ofReal (ℓ ^ d) *
          ∫⁻ X, g (bcBogEdgeMap c ℓ E X) ∂volume := by
      exact lintegral_const_mul'' (μ := volume)
        (ENNReal.ofReal (ℓ ^ d)) hg

private theorem bcBogEdgeMap_global_nullPreimage {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (A : Set (GKEK.Pos d)) (hA : MeasurableSet A) (hnull : volume A = 0) :
    volume (bcBogEdgeMap c ℓ E ⁻¹' A) = 0 := by
  classical
  have hcont : Continuous (bcBogEdgeMap c ℓ E) :=
    continuous_iff_continuousAt.mpr fun X =>
      (bcBogEdgeMap_hasFDerivAt c ℓ E X).continuousAt
  let Apre := bcBogEdgeMap c ℓ E ⁻¹' A
  have hApre : MeasurableSet Apre := hA.preimage hcont.measurable
  let g := bcBog_indicator A
  have hg : AEMeasurable (fun X => g (bcBogEdgeMap c ℓ E X)) volume := by
    have hfun : (fun X => g (bcBogEdgeMap c ℓ E X)) = bcBog_indicator Apre := by
      funext X
      simp only [g, bcBog_indicator, Set.indicator_apply, Apre, Set.mem_preimage]
    rw [hfun]
    exact (measurable_const.indicator hApre).aemeasurable
  have hchange := bcBogEdgeMap_lintegral_univ c ℓ hℓ E g hg
  have hleft : ∫⁻ x, g x ∂volume = volume A := by
    simpa [g, bcBog_indicator] using
      (bcBog_lintegral_indicator_inter Set.univ A MeasurableSet.univ hA)
  have hright : ∫⁻ X, g (bcBogEdgeMap c ℓ E X) ∂volume = volume Apre := by
    have hfun : (fun X => g (bcBogEdgeMap c ℓ E X)) = bcBog_indicator Apre := by
      funext X
      simp only [g, bcBog_indicator, Set.indicator_apply, Apre, Set.mem_preimage]
    rw [hfun]
    simpa [bcBog_indicator] using
      (bcBog_lintegral_indicator_inter Set.univ Apre MeasurableSet.univ hApre)
  have hzero : ENNReal.ofReal (ℓ ^ d) * volume Apre = 0 := by
    calc
      ENNReal.ofReal (ℓ ^ d) * volume Apre =
          ENNReal.ofReal (ℓ ^ d) * ∫⁻ X, g (bcBogEdgeMap c ℓ E X) ∂volume := by
            rw [hright]
      _ = ∫⁻ x, g x ∂volume := hchange.symm
      _ = volume A := hleft
      _ = 0 := hnull
  rcases (mul_eq_zero.mp hzero) with hzero | hzero
  · have : ENNReal.ofReal (ℓ ^ d) ≠ 0 := by
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      positivity
    exact (this hzero).elim
  · exact hzero

private theorem bcBogEdgeMap_quasiMeasurePreserving_global {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    MeasureTheory.QuasiMeasurePreserving (bcBogEdgeMap c ℓ E) volume volume := by
  have hcont : Continuous (bcBogEdgeMap c ℓ E) :=
    continuous_iff_continuousAt.mpr fun X =>
      (bcBogEdgeMap_hasFDerivAt c ℓ E X).continuousAt
  refine ⟨hcont.measurable.aemeasurable, ?_⟩
  apply MeasureTheory.Measure.AbsolutelyContinuous.mk
  intro A hA hnull
  rw [Measure.map_apply_of_aemeasurable hcont.measurable.aemeasurable hA]
  exact bcBogEdgeMap_global_nullPreimage c ℓ hℓ E A hA hnull

private theorem bcBogEdgeMapInv_quasiMeasurePreserving_global {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    MeasureTheory.QuasiMeasurePreserving (bcBogEdgeMapInv c ℓ E) volume volume := by
  let c' : GKEK.Pos d := -(ℓ⁻¹ • E.symm c)
  have hℓ' : 0 < ℓ⁻¹ := inv_pos.mpr hℓ
  have hEq : bcBogEdgeMapInv c ℓ E = bcBogEdgeMap c' ℓ⁻¹ E.symm := by
    funext x
    simp only [bcBogEdgeMapInv, bcBogEdgeMap, map_smul, map_sub]
    rw [smul_sub]
    simp only [c']
    abel
  rw [hEq]
  exact bcBogEdgeMap_quasiMeasurePreserving_global c' ℓ⁻¹ hℓ' E.symm


private theorem bcBogEdgeMapInv_indicator_change {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (A : Set (GKEK.Pos d)) (hA : MeasurableSet A) :
    volume ({x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} ∩
      bcBogEdgeMapInv c ℓ E ⁻¹' A) =
      ENNReal.ofReal (ℓ ^ d) * volume ({x | ∀ i : Fin d, |x i| < 1 / 2} ∩ A) := by
  classical
  let Q := {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ := {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}
  let Ainv := bcBogEdgeMapInv c ℓ E ⁻¹' A
  let g : GKEK.Pos d → ℝ≥0∞ := bcBog_indicator Ainv
  have hQ : MeasurableSet Q := (bcBog_edgeCube_isOpen c ℓ E).measurableSet
  have hQ₁ : MeasurableSet Q₁ := bcBog_unitCube_isOpen.measurableSet
  have hAinv : MeasurableSet Ainv := hA.preimage (bcBogEdgeMapInv_continuous c ℓ E).measurable
  have hpoint : (fun X => g (bcBogEdgeMap c ℓ E X)) =
      bcBog_indicator A := by
    funext X
    simp only [g, bcBog_indicator, Set.indicator_apply, Ainv, Set.mem_preimage,
      ]
    rw [bcBogEdgeMap_mapInv c ℓ hℓ E X]
  have hAfun : Measurable (bcBog_indicator A) := by
    simpa [bcBog_indicator] using measurable_const.indicator hA
  have hg : AEMeasurable (fun X => g (bcBogEdgeMap c ℓ E X)) (volume.restrict Q₁) := by
    rw [hpoint]
    exact hAfun.aemeasurable
  have hchange := bcBogEdgeMap_lintegral c ℓ hℓ E g hg
  calc
    volume (Q ∩ Ainv) = ∫⁻ x in Q, g x ∂volume := by
      simpa [g, Ainv, bcBog_indicator, Set.inter_comm] using
        (bcBog_lintegral_indicator_inter Q Ainv hQ hAinv).symm
    _ = ENNReal.ofReal (ℓ ^ d) *
        ∫⁻ X in Q₁, g (bcBogEdgeMap c ℓ E X) ∂volume := hchange
    _ = ENNReal.ofReal (ℓ ^ d) * volume (Q₁ ∩ A) := by
      rw [hpoint, bcBog_lintegral_indicator_inter Q₁ A hQ₁ hA]

-- This specialization normalizes the affine indicator formula and both restricted cubes.
set_option maxHeartbeats 400000 in
private theorem bcBogEdgeMapInv_nullPreimage {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (A : Set (GKEK.Pos d)) (hA : MeasurableSet A)
    (hnull : volume.restrict {x | ∀ i : Fin d, |x i| < 1 / 2} A = 0) :
    volume.restrict {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
      (bcBogEdgeMapInv c ℓ E ⁻¹' A) = 0 := by
  have hpre : MeasurableSet (bcBogEdgeMapInv c ℓ E ⁻¹' A) :=
    hA.preimage (bcBogEdgeMapInv_continuous c ℓ E).measurable
  rw [Measure.restrict_apply hA] at hnull
  have hQ₁zero : volume ({x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2} ∩ A) = 0 := by
    simpa [Set.inter_comm] using hnull
  have hzero := bcBogEdgeMapInv_indicator_change c ℓ hℓ E A hA
  rw [hQ₁zero, mul_zero] at hzero
  rw [Measure.restrict_apply hpre]
  simpa [Set.inter_comm] using hzero

private theorem bcBogEdgeMapInv_quasiMeasurePreserving {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    MeasureTheory.QuasiMeasurePreserving (bcBogEdgeMapInv c ℓ E)
      (volume.restrict {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2})
      (volume.restrict {x | ∀ i : Fin d, |x i| < 1 / 2}) := by
  classical
  have hcont := bcBogEdgeMapInv_continuous c ℓ E
  refine ⟨hcont.measurable.aemeasurable, ?_⟩
  apply MeasureTheory.Measure.AbsolutelyContinuous.mk
  intro A hA hnull
  rw [Measure.map_apply_of_aemeasurable hcont.measurable.aemeasurable hA]
  exact bcBogEdgeMapInv_nullPreimage c ℓ hℓ E A hA hnull

private theorem bcBog_scalar_L2_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (f : GKEK.Pos d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2})) :
    eLpNorm f 2 (volume.restrict
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}) =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
        eLpNorm (fun X => f (bcBogEdgeMap c ℓ E X)) 2
          (volume.restrict {x | ∀ i : Fin d, |x i| < 1 / 2}) := by
  let Q := {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ := {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}
  let F := fun X => f (bcBogEdgeMap c ℓ E X)
  have hQP := bcBogEdgeMap_quasiMeasurePreserving c ℓ hℓ E
  have hF : AEStronglyMeasurable F (volume.restrict Q₁) := by
    exact hf.comp_quasiMeasurePreserving hQP
  have hF' : AEStronglyMeasurable (fun X => f (bcBogEdgeMap c ℓ E X))
      (volume.restrict Q₁) := by
    simpa only [F] using hF
  have hF_enorm : AEMeasurable (fun X => ‖F X‖ₑ) (volume.restrict Q₁) :=
    hF.eNorm
  have hg : AEMeasurable (fun X => ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ (2 : ℝ))
      (volume.restrict Q₁) := by
    simpa [F] using hF_enorm.pow_const (2 : ℝ)
  have hchange := bcBogEdgeMap_lintegral c ℓ hℓ E
    (fun x => ‖f x‖ₑ ^ (2 : ℝ)) hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF']
  have hchange' :
      ∫⁻ x in Q, ‖f x‖ₑ ^ ENNReal.toReal 2 ∂volume =
        ENNReal.ofReal (ℓ ^ d) *
          ∫⁻ X in Q₁, ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ ENNReal.toReal 2 ∂volume := by
    simpa only [Q, Q₁, F, ENNReal.toReal_ofNat] using hchange
  have hfac : ENNReal.ofReal (ℓ ^ d) ^ (1 / ENNReal.toReal 2) =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) := by
    rw [ENNReal.toReal_ofNat]
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hℓ.le _) (by norm_num)]
    apply congrArg ENNReal.ofReal
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]
    congr 1
    ring
  calc
    (∫⁻ x in Q, ‖f x‖ₑ ^ ENNReal.toReal 2 ∂volume) ^
        (1 / ENNReal.toReal 2) =
      (ENNReal.ofReal (ℓ ^ d) *
        ∫⁻ X in Q₁, ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ ENNReal.toReal 2 ∂volume) ^
          (1 / ENNReal.toReal 2) := by
            exact congrArg (fun z : ℝ≥0∞ => z ^ (1 / ENNReal.toReal 2)) hchange'
    _ = ENNReal.ofReal (ℓ ^ d) ^ (1 / ENNReal.toReal 2) *
        (∫⁻ X in Q₁, ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ ENNReal.toReal 2 ∂volume) ^
          (1 / ENNReal.toReal 2) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
        (∫⁻ X in Q₁, ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ ENNReal.toReal 2 ∂volume) ^
          (1 / ENNReal.toReal 2) := by
            rw [hfac]

private theorem bcBog_scalar_L2_rescale_univ {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (f : GKEK.Pos d → ℝ) (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
      eLpNorm (fun X => f (bcBogEdgeMap c ℓ E X)) 2 volume := by
  let F := fun X => f (bcBogEdgeMap c ℓ E X)
  have hQP := bcBogEdgeMap_quasiMeasurePreserving_global c ℓ hℓ E
  have hF : AEStronglyMeasurable F volume := hf.comp_quasiMeasurePreserving hQP
  have hF' : AEStronglyMeasurable (fun X => f (bcBogEdgeMap c ℓ E X)) volume := by
    simpa only [F] using hF
  have hg : AEMeasurable (fun X => ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ (2 : ℝ)) volume := by
    have hnorm : AEMeasurable (fun X => ‖F X‖ₑ) volume := hF.eNorm
    simpa [F] using hnorm.pow_const (2 : ℝ)
  have hchange := bcBogEdgeMap_lintegral_univ c ℓ hℓ E
    (fun x => ‖f x‖ₑ ^ (2 : ℝ)) hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF']
  have hchange' :
      ∫⁻ x, ‖f x‖ₑ ^ ENNReal.toReal 2 ∂volume =
        ENNReal.ofReal (ℓ ^ d) *
          ∫⁻ X, ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ ENNReal.toReal 2 ∂volume := by
    simpa only [F, ENNReal.toReal_ofNat] using hchange
  have hfac : ENNReal.ofReal (ℓ ^ d) ^ (1 / ENNReal.toReal 2) =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) := by
    rw [ENNReal.toReal_ofNat]
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hℓ.le _) (by norm_num)]
    apply congrArg ENNReal.ofReal
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]
    congr 1
    ring
  calc
    (∫⁻ x, ‖f x‖ₑ ^ ENNReal.toReal 2 ∂volume) ^
        (1 / ENNReal.toReal 2) =
      (ENNReal.ofReal (ℓ ^ d) *
        ∫⁻ X, ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ ENNReal.toReal 2 ∂volume) ^
          (1 / ENNReal.toReal 2) := by
            exact congrArg (fun z : ℝ≥0∞ => z ^ (1 / ENNReal.toReal 2)) hchange'
    _ = ENNReal.ofReal (ℓ ^ d) ^ (1 / ENNReal.toReal 2) *
        (∫⁻ X, ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ ENNReal.toReal 2 ∂volume) ^
          (1 / ENNReal.toReal 2) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
        (∫⁻ X, ‖f (bcBogEdgeMap c ℓ E X)‖ₑ ^ ENNReal.toReal 2 ∂volume) ^
          (1 / ENNReal.toReal 2) := by rw [hfac]

private theorem bcBog_scalar_L2_rescale_univ_all {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (f : GKEK.Pos d → ℝ) :
    eLpNorm f 2 volume = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
      eLpNorm (fun X => f (bcBogEdgeMap c ℓ E X)) 2 volume := by
  have hQP := bcBogEdgeMap_quasiMeasurePreserving_global c ℓ hℓ E
  by_cases hf : AEStronglyMeasurable f volume
  · exact bcBog_scalar_L2_rescale_univ c ℓ hℓ E f hf
  · have hF : ¬AEStronglyMeasurable (fun X => f (bcBogEdgeMap c ℓ E X)) volume := by
      intro hF
      have hInv := bcBogEdgeMapInv_quasiMeasurePreserving_global c ℓ hℓ E
      have hpre := hF.comp_quasiMeasurePreserving hInv
      apply hf
      simpa only [Function.comp_def, bcBogEdgeMapInv_map c ℓ hℓ E] using hpre
    rw [eLpNorm_of_not_aestronglyMeasurable hf,
      eLpNorm_of_not_aestronglyMeasurable hF]
    have hfactor : ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) ≠ 0 := by
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      exact Real.rpow_pos_of_pos hℓ _
    simp [hfactor]

private theorem bcBog_memLp_comp_edge_iff {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (g : GKEK.Pos d → ℝ) :
    MemLp g (2 : ℝ≥0∞) volume ↔
      MemLp (fun X => g (bcBogEdgeMap c ℓ E X)) (2 : ℝ≥0∞) volume := by
  have hscale := bcBog_scalar_L2_rescale_univ_all c ℓ hℓ E g
  have hcoefpos : 0 < ℓ ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hℓ _
  have hcoef : ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) < (⊤ : ℝ≥0∞) :=
    ENNReal.ofReal_lt_top
  have hcoef0 : ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hcoefpos).ne'
  rw [memLp_iff, memLp_iff, hscale]
  constructor
  · intro h
    rw [ENNReal.mul_lt_top_iff] at h
    rcases h with ⟨_, h⟩ | h | h
    · exact h
    · exact False.elim (hcoef0 h)
    · rw [h]
      exact ENNReal.zero_lt_top
  · intro h
    rw [ENNReal.mul_lt_top_iff]
    exact Or.inl ⟨hcoef, h⟩

private theorem bcBog_ambient_memLp_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ) :
    ((∀ i, MemLp (fun x => W x i) (2 : ℝ≥0∞) volume) ∧
      ∀ i j, MemLp (DW i j) (2 : ℝ≥0∞) volume) ↔
    ((∀ i, MemLp (fun X => (ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))) i)
      (2 : ℝ≥0∞) volume) ∧
      ∀ i j, MemLp (fun X =>
        ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
          ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) *
            (E (EuclideanSpace.single j 1)) b) (2 : ℝ≥0∞) volume) := by
  let W1 : GKEK.Pos d → GKEK.Pos d :=
    fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))
  let DW1 : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j X =>
    ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
      ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) * (E (EuclideanSpace.single j 1)) b
  let cInv : GKEK.Pos d := -(ℓ⁻¹ • E.symm c)
  have hℓInv : 0 < ℓ⁻¹ := inv_pos.mpr hℓ
  have hInvMap : bcBogEdgeMapInv c ℓ E = bcBogEdgeMap cInv ℓ⁻¹ E.symm := by
    funext x
    simp only [bcBogEdgeMapInv, bcBogEdgeMap, map_smul, map_sub]
    rw [smul_sub]
    simp only [cInv]
    abel
  constructor
  · rintro ⟨hW, hDW⟩
    refine ⟨?_, ?_⟩
    · intro i
      have hcomp (a : Fin d) : MemLp (fun X => W (bcBogEdgeMap c ℓ E X) a)
          (2 : ℝ≥0∞) volume :=
        (bcBog_memLp_comp_edge_iff c ℓ hℓ E (fun x => W x a)).mp (hW a)
      have hsum := memLp_finsetSum Finset.univ fun a _ =>
        (hcomp a).const_mul (ℓ⁻¹ * (E (EuclideanSpace.single i 1)) a)
      have heq : (fun X => W1 X i) = fun X => ∑ a : Fin d,
          (ℓ⁻¹ * (E (EuclideanSpace.single i 1)) a) *
            W (bcBogEdgeMap c ℓ E X) a := by
        funext X
        simp [W1, bcBog_symm_coord, Finset.mul_sum, mul_assoc]
      rw [heq]
      exact hsum
    · intro i j
      have hcomp (a b : Fin d) :
          MemLp (fun X => DW a b (bcBogEdgeMap c ℓ E X)) (2 : ℝ≥0∞) volume :=
        (bcBog_memLp_comp_edge_iff c ℓ hℓ E (DW a b)).mp (hDW a b)
      have hinner (a : Fin d) :
          MemLp (fun X => ∑ b : Fin d,
            DW a b (bcBogEdgeMap c ℓ E X) * (E (EuclideanSpace.single j 1)) b)
            (2 : ℝ≥0∞) volume :=
        memLp_finsetSum Finset.univ fun b _ =>
          (hcomp a b).mul_const ((E (EuclideanSpace.single j 1)) b)
      have hsum := memLp_finsetSum Finset.univ fun a _ =>
        (hinner a).const_mul ((E (EuclideanSpace.single i 1)) a)
      simpa [DW1] using hsum
  · rintro ⟨hW1, hDW1⟩
    refine ⟨?_, ?_⟩
    · intro a
      have hcomp (i : Fin d) :
          MemLp (fun x => W1 (bcBogEdgeMapInv c ℓ E x) i)
            (2 : ℝ≥0∞) volume := by
        have h := (bcBog_memLp_comp_edge_iff cInv ℓ⁻¹ hℓInv E.symm
          (fun X => W1 X i)).mp (hW1 i)
        simpa only [hInvMap] using h
      have hrec (x : GKEK.Pos d) :
          W x a = ℓ * ∑ i : Fin d,
            (E (EuclideanSpace.single i 1)) a * W1 (bcBogEdgeMapInv c ℓ E x) i := by
        have hv : W x = ℓ • E (W1 (bcBogEdgeMapInv c ℓ E x)) := by
          change W x = ℓ • E (ℓ⁻¹ • E.symm
            (W (bcBogEdgeMap c ℓ E (bcBogEdgeMapInv c ℓ E x))))
          rw [bcBogEdgeMapInv_map c ℓ hℓ E x, map_smul, smul_smul,
            mul_inv_cancel₀ hℓ.ne', one_smul, E.apply_symm_apply]
        calc
          W x a = (ℓ • E (W1 (bcBogEdgeMapInv c ℓ E x))) a :=
            congrArg (fun v : GKEK.Pos d => v a) hv
          _ = ℓ * (E (W1 (bcBogEdgeMapInv c ℓ E x))) a := by simp
          _ = ℓ * ∑ i : Fin d,
              (E (EuclideanSpace.single i 1)) a * W1 (bcBogEdgeMapInv c ℓ E x) i := by
            rw [bcBog_E_coord]
      have hsum := memLp_finsetSum Finset.univ fun i _ =>
        (hcomp i).const_mul (ℓ * (E (EuclideanSpace.single i 1)) a)
      have heq : (fun x => W x a) = fun x =>
          ℓ * ∑ i : Fin d,
            (E (EuclideanSpace.single i 1)) a * W1 (bcBogEdgeMapInv c ℓ E x) i := by
        funext x
        exact hrec x
      rw [heq]
      simpa [Finset.mul_sum, mul_assoc] using hsum
    · intro a b
      have hcomp (i j : Fin d) :
          MemLp (fun x => DW1 i j (bcBogEdgeMapInv c ℓ E x))
            (2 : ℝ≥0∞) volume := by
        have h := (bcBog_memLp_comp_edge_iff cInv ℓ⁻¹ hℓInv E.symm
          (DW1 i j)).mp (hDW1 i j)
        simpa only [hInvMap] using h
      have hinner (i : Fin d) : MemLp (fun x => ∑ j : Fin d,
          DW1 i j (bcBogEdgeMapInv c ℓ E x) *
            (E (EuclideanSpace.single j 1)) b) (2 : ℝ≥0∞) volume :=
        memLp_finsetSum Finset.univ fun j _ =>
          (hcomp i j).mul_const ((E (EuclideanSpace.single j 1)) b)
      have hsum := memLp_finsetSum Finset.univ fun i _ =>
        (hinner i).const_mul ((E (EuclideanSpace.single i 1)) a)
      have heq : (fun x => DW a b x) = fun x =>
          ∑ i : Fin d, (E (EuclideanSpace.single i 1)) a *
            ∑ j : Fin d, DW1 i j (bcBogEdgeMapInv c ℓ E x) *
              (E (EuclideanSpace.single j 1)) b := by
        funext x
        have h := bcBog_DW_recover E (fun a b => DW a b x) a b
        simpa [DW1, bcBogEdgeMapInv_map c ℓ hℓ E] using h
      change MemLp (fun x => DW a b x) (2 : ℝ≥0∞) volume
      rw [heq]
      exact hsum


private theorem bcBog_coordinate_product_left {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ)
    (A B U V : Fin d → ℝ) :
    (ℓ⁻¹ * ∑ a : Fin d, A a * U a) *
        (ℓ * ∑ b : Fin d, B b * V b) =
      ∑ a : Fin d, ∑ b : Fin d, A a * B b * (U a * V b) := by
  calc
    _ = (∑ a : Fin d, A a * U a) * (∑ b : Fin d, B b * V b) := by
      calc
        _ = (ℓ⁻¹ * ℓ) *
            ((∑ a : Fin d, A a * U a) * (∑ b : Fin d, B b * V b)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hℓ.ne', one_mul]
    _ = _ := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring

private theorem bcBog_coordinate_product_right {d : ℕ}
    (A B : Fin d → ℝ) (D : Fin d → Fin d → ℝ) (φ : ℝ) :
    (∑ a : Fin d, A a * ∑ b : Fin d, D a b * B b) * φ =
      ∑ a : Fin d, ∑ b : Fin d, A a * B b * (D a b * φ) := by
  calc
    _ = ∑ a : Fin d, (A a * (∑ b : Fin d, D a b * B b)) * φ := by
      rw [Finset.sum_mul]
    _ = ∑ a : Fin d, A a * ((∑ b : Fin d, D a b * B b) * φ) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = ∑ a : Fin d, ∑ b : Fin d, A a * ((D a b * B b) * φ) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_mul, Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring

private theorem bcBog_integral_double_sum {d : ℕ} (A B : Fin d → ℝ)
    (g : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hg : ∀ a b, Integrable (g a b) volume) :
    ∫ X, ∑ a : Fin d, ∑ b : Fin d, A a * B b * g a b X ∂volume =
      ∑ a : Fin d, ∑ b : Fin d, A a * B b * ∫ X, g a b X ∂volume := by
  have hterm (a b : Fin d) :
      Integrable (fun X => A a * B b * g a b X) volume := by
    exact (hg a b).const_mul _
  have hinner (a : Fin d) :
      Integrable (fun X => ∑ b : Fin d, A a * B b * g a b X) volume :=
    integrable_finsetSum Finset.univ fun b _ => hterm a b
  calc
    _ = ∑ a : Fin d, ∫ X, ∑ b : Fin d, A a * B b * g a b X ∂volume := by
      simpa using integral_finsetSum Finset.univ (fun a _ => hinner a)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [integral_finsetSum Finset.univ (fun b _ => hterm a b)]
      simp only [integral_const_mul]

set_option linter.style.haveILetI false in
private theorem bcBog_ambient_weak_forward {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW : ∀ i, MemLp (fun x => W x i) (2 : ℝ≥0∞) volume)
    (hDW : ∀ i j, MemLp (DW i j) (2 : ℝ≥0∞) volume)
    (hweak : ∀ i j (φ : GKEK.Pos d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, W x i * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
        -∫ x, DW i j x * φ x ∂volume) :
    ∀ i j (φ : GKEK.Pos d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ X, (ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))) i *
          fderiv ℝ φ X (EuclideanSpace.single j 1) ∂volume =
        -∫ X, (∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
          ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) *
            (E (EuclideanSpace.single j 1)) b) * φ X ∂volume := by
  let W1 : GKEK.Pos d → GKEK.Pos d :=
    fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))
  let DW1 : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j X =>
    ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
      ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) * (E (EuclideanSpace.single j 1)) b
  let cInv : GKEK.Pos d := -(ℓ⁻¹ • E.symm c)
  have hInvMap : bcBogEdgeMapInv c ℓ E = bcBogEdgeMap cInv ℓ⁻¹ E.symm := by
    funext x
    simp only [bcBogEdgeMapInv, bcBogEdgeMap, map_smul, map_sub]
    rw [smul_sub]
    simp only [cInv]
    abel
  intro i j φ hφ hφc
  let Φ : GKEK.Pos d → ℝ := fun x => φ (bcBogEdgeMapInv c ℓ E x)
  have hInvSmooth : ContDiff ℝ ∞ (bcBogEdgeMapInv c ℓ E) := by
    rw [hInvMap]
    change ContDiff ℝ ∞ (fun x => cInv + E.symm (ℓ⁻¹ • x))
    fun_prop
  have hΦsmooth : ContDiff ℝ ∞ Φ := by
    exact hφ.comp hInvSmooth
  have hΦcompact : HasCompactSupport Φ := by
    dsimp [Φ]
    exact hφc.comp_homeomorph (bcBogEdgeHomeomorph c ℓ hℓ E).symm
  have hderiv (X : GKEK.Pos d) (b : Fin d) :
      fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1) =
        ℓ⁻¹ * ∑ k : Fin d, (E (EuclideanSpace.single k 1)) b *
          fderiv ℝ φ X (EuclideanSpace.single k 1) := by
    have h := bcBog_fderiv_edgeInvCoord c ℓ E φ hφ
      (bcBogEdgeMap c ℓ E X) b
    rw [bcBogEdgeMap_mapInv c ℓ hℓ E X] at h
    simpa [Φ] using h
  have hderiv_sum (X : GKEK.Pos d) (k : Fin d) :
      ∑ b : Fin d, (E (EuclideanSpace.single k 1)) b *
          fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1) =
        ℓ⁻¹ * fderiv ℝ φ X (EuclideanSpace.single k 1) := by
    calc
      _ = ∑ b : Fin d, (E (EuclideanSpace.single k 1)) b *
            (ℓ⁻¹ * ∑ j : Fin d, (E (EuclideanSpace.single j 1)) b *
              fderiv ℝ φ X (EuclideanSpace.single j 1)) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [hderiv]
      _ = ℓ⁻¹ * ∑ b : Fin d, (E (EuclideanSpace.single k 1)) b *
            ∑ j : Fin d, (E (EuclideanSpace.single j 1)) b *
              fderiv ℝ φ X (EuclideanSpace.single j 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = ℓ⁻¹ * ∑ j : Fin d,
            (∑ b : Fin d, (E (EuclideanSpace.single k 1)) b *
              (E (EuclideanSpace.single j 1)) b) *
              fderiv ℝ φ X (EuclideanSpace.single j 1) := by
        congr 1
        calc
          _ = ∑ b : Fin d, ∑ j : Fin d,
                (E (EuclideanSpace.single k 1)) b *
                  ((E (EuclideanSpace.single j 1)) b *
                    fderiv ℝ φ X (EuclideanSpace.single j 1)) := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [Finset.mul_sum]
          _ = ∑ j : Fin d, ∑ b : Fin d,
                (E (EuclideanSpace.single k 1)) b *
                  ((E (EuclideanSpace.single j 1)) b *
                    fderiv ℝ φ X (EuclideanSpace.single j 1)) := by
            rw [Finset.sum_comm]
          _ = ∑ j : Fin d,
                (∑ b : Fin d,
                  (E (EuclideanSpace.single k 1)) b *
                    (E (EuclideanSpace.single j 1)) b) *
                  fderiv ℝ φ X (EuclideanSpace.single j 1) := by
            apply Finset.sum_congr rfl
            intro j hj
            calc
              _ = ∑ b : Fin d,
                    ((E (EuclideanSpace.single k 1)) b *
                      (E (EuclideanSpace.single j 1)) b) *
                        fderiv ℝ φ X (EuclideanSpace.single j 1) := by
                  apply Finset.sum_congr rfl
                  intro b hb
                  ring
              _ = _ := by
                symm
                simpa using
                  (Finset.sum_mul Finset.univ
                    (fun b : Fin d =>
                      (E (EuclideanSpace.single k 1)) b *
                        (E (EuclideanSpace.single j 1)) b)
                    (fderiv ℝ φ X (EuclideanSpace.single j 1)))
      _ = ℓ⁻¹ * fderiv ℝ φ X (EuclideanSpace.single k 1) := by
        congr 1
        calc
          _ = ∑ j : Fin d,
                (if k = j then 1 else 0) *
                  fderiv ℝ φ X (EuclideanSpace.single j 1) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [(bcBog_E_coeff_orthogonal E).1 k j]
          _ = fderiv ℝ φ X (EuclideanSpace.single k 1) := by simp
  have hderiv_recover (X : GKEK.Pos d) (k : Fin d) :
      fderiv ℝ φ X (EuclideanSpace.single k 1) =
        ℓ * ∑ b : Fin d, (E (EuclideanSpace.single k 1)) b *
          fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1) := by
    rw [hderiv_sum]
    field_simp [hℓ.ne']
  have hWcoord (X : GKEK.Pos d) : W1 X i =
      ℓ⁻¹ * ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        W (bcBogEdgeMap c ℓ E X) a := by
    change ℓ⁻¹ * (E.symm (W (bcBogEdgeMap c ℓ E X))) i = _
    rw [bcBog_symm_coord]
  have hpointL (X : GKEK.Pos d) :
      W1 X i * fderiv ℝ φ X (EuclideanSpace.single j 1) =
        ∑ a : Fin d, ∑ b : Fin d,
          (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single j 1)) b *
            (W (bcBogEdgeMap c ℓ E X) a *
              fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1)) := by
    rw [hWcoord, hderiv_recover]
    exact bcBog_coordinate_product_left ℓ hℓ
      (fun a => (E (EuclideanSpace.single i 1)) a)
      (fun b => (E (EuclideanSpace.single j 1)) b)
      (fun a => W (bcBogEdgeMap c ℓ E X) a)
      (fun b => fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1))
  have hpointR (X : GKEK.Pos d) :
      DW1 i j X * Φ (bcBogEdgeMap c ℓ E X) =
        ∑ a : Fin d, ∑ b : Fin d,
          (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single j 1)) b *
            (DW a b (bcBogEdgeMap c ℓ E X) * Φ (bcBogEdgeMap c ℓ E X)) := by
    change (∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) *
          (E (EuclideanSpace.single j 1)) b) * Φ (bcBogEdgeMap c ℓ E X) = _
    exact bcBog_coordinate_product_right
      (fun a => (E (EuclideanSpace.single i 1)) a)
      (fun b => (E (EuclideanSpace.single j 1)) b)
      (fun a b => DW a b (bcBogEdgeMap c ℓ E X))
      (Φ (bcBogEdgeMap c ℓ E X))
  letI bcBogHolderTriple : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
    constructor
    simpa using ENNReal.inv_two_add_inv_two
  have hWcomp (a : Fin d) :
      MemLp (fun X => W (bcBogEdgeMap c ℓ E X) a) (2 : ℝ≥0∞) volume :=
    (bcBog_memLp_comp_edge_iff c ℓ hℓ E (fun x => W x a)).mp (hW a)
  have hDcomp (a b : Fin d) :
      MemLp (fun X => DW a b (bcBogEdgeMap c ℓ E X)) (2 : ℝ≥0∞) volume :=
    (bcBog_memLp_comp_edge_iff c ℓ hℓ E (DW a b)).mp (hDW a b)
  have hΦLp : MemLp Φ (2 : ℝ≥0∞) volume :=
    hΦsmooth.continuous.memLp_of_hasCompactSupport hΦcompact
  have hΦcomp : MemLp (fun X => Φ (bcBogEdgeMap c ℓ E X))
      (2 : ℝ≥0∞) volume :=
    (bcBog_memLp_comp_edge_iff c ℓ hℓ E Φ).mp hΦLp
  have hΦderiv (b : Fin d) :
      MemLp (fun X => fderiv ℝ Φ (bcBogEdgeMap c ℓ E X)
        (EuclideanSpace.single b 1)) (2 : ℝ≥0∞) volume :=
    (bcBog_memLp_comp_edge_iff c ℓ hℓ E
      (fun x => fderiv ℝ Φ x (EuclideanSpace.single b 1))).mp
      (bcBog_test_fderiv_memLp Φ hΦsmooth hΦcompact b)
  have hprodL (a b : Fin d) : Integrable
      (fun X => W (bcBogEdgeMap c ℓ E X) a *
        fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1)) volume :=
    (hWcomp a).integrable_mul (hΦderiv b)
  have hprodR (a b : Fin d) : Integrable
      (fun X => DW a b (bcBogEdgeMap c ℓ E X) *
        Φ (bcBogEdgeMap c ℓ E X)) volume :=
    (hDcomp a b).integrable_mul hΦcomp
  have hLeftSum :
      ∫ X, W1 X i * fderiv ℝ φ X (EuclideanSpace.single j 1) ∂volume =
        ∑ a : Fin d, ∑ b : Fin d,
          (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single j 1)) b *
            ∫ X, W (bcBogEdgeMap c ℓ E X) a *
              fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1) ∂volume := by
    calc
      _ = ∫ X, ∑ a : Fin d, ∑ b : Fin d,
            (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single j 1)) b *
              (W (bcBogEdgeMap c ℓ E X) a *
                fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1)) ∂volume :=
        integral_congr_ae (Filter.Eventually.of_forall hpointL)
      _ = _ := bcBog_integral_double_sum
        (fun a => (E (EuclideanSpace.single i 1)) a)
        (fun b => (E (EuclideanSpace.single j 1)) b)
        (fun a b X => W (bcBogEdgeMap c ℓ E X) a *
          fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1)) hprodL
  have hRightSum :
      ∫ X, DW1 i j X * Φ (bcBogEdgeMap c ℓ E X) ∂volume =
        ∑ a : Fin d, ∑ b : Fin d,
          (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single j 1)) b *
            ∫ X, DW a b (bcBogEdgeMap c ℓ E X) *
              Φ (bcBogEdgeMap c ℓ E X) ∂volume := by
    calc
      _ = ∫ X, ∑ a : Fin d, ∑ b : Fin d,
            (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single j 1)) b *
              (DW a b (bcBogEdgeMap c ℓ E X) * Φ (bcBogEdgeMap c ℓ E X)) ∂volume :=
        integral_congr_ae (Filter.Eventually.of_forall hpointR)
      _ = _ := bcBog_integral_double_sum
        (fun a => (E (EuclideanSpace.single i 1)) a)
        (fun b => (E (EuclideanSpace.single j 1)) b)
        (fun a b X => DW a b (bcBogEdgeMap c ℓ E X) * Φ (bcBogEdgeMap c ℓ E X)) hprodR
  have hunit (a b : Fin d) :
      ∫ X, W (bcBogEdgeMap c ℓ E X) a *
          fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1) ∂volume =
        -∫ X, DW a b (bcBogEdgeMap c ℓ E X) * Φ (bcBogEdgeMap c ℓ E X) ∂volume := by
    have hs := hweak a b Φ hΦsmooth hΦcompact
    have hleft := bcBogEdgeMap_integral_univ c ℓ hℓ E
      (fun x => W x a * fderiv ℝ Φ x (EuclideanSpace.single b 1))
    have hright := bcBogEdgeMap_integral_univ c ℓ hℓ E (fun x => DW a b x * Φ x)
    rw [hleft, hright] at hs
    have hs' : ℓ ^ d *
        (∫ X, W (bcBogEdgeMap c ℓ E X) a *
          fderiv ℝ Φ (bcBogEdgeMap c ℓ E X) (EuclideanSpace.single b 1) ∂volume) =
        ℓ ^ d * (-∫ X, DW a b (bcBogEdgeMap c ℓ E X) *
          Φ (bcBogEdgeMap c ℓ E X) ∂volume) := by
      simpa only [smul_eq_mul, ← mul_neg] using hs
    exact mul_left_cancel₀ (pow_ne_zero d hℓ.ne') hs'
  rw [hLeftSum]
  calc
    _ = -(∑ a : Fin d, ∑ b : Fin d,
          (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single j 1)) b *
            ∫ X, DW a b (bcBogEdgeMap c ℓ E X) *
              Φ (bcBogEdgeMap c ℓ E X) ∂volume) := by
      simp_rw [hunit, mul_neg]
      calc
        _ = ∑ a : Fin d, -(∑ b : Fin d,
              (E (EuclideanSpace.single i 1)) a * (E (EuclideanSpace.single j 1)) b *
                ∫ X, DW a b (bcBogEdgeMap c ℓ E X) *
                  Φ (bcBogEdgeMap c ℓ E X) ∂volume) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_neg_distrib]
        _ = _ := by rw [Finset.sum_neg_distrib]
    _ = -∫ X, DW1 i j X * Φ (bcBogEdgeMap c ℓ E X) ∂volume := by
      rw [hRightSum]
    _ = -∫ X, (∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
          ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) *
            (E (EuclideanSpace.single j 1)) b) * φ X ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards with X
      simp only [DW1, Φ, bcBogEdgeMap_mapInv c ℓ hℓ E X]

private theorem bcBog_ambientH1_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ) :
    bcBogAmbientH1 W DW ↔
      bcBogAmbientH1
        (fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X)))
        (fun i j X => ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
          ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) *
            (E (EuclideanSpace.single j 1)) b) := by
  let W1 : GKEK.Pos d → GKEK.Pos d :=
    fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))
  let DW1 : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j X =>
    ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
      ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) *
        (E (EuclideanSpace.single j 1)) b
  let cInv : GKEK.Pos d := -(ℓ⁻¹ • E.symm c)
  have hℓInv : 0 < ℓ⁻¹ := inv_pos.mpr hℓ
  have hInvMap : bcBogEdgeMapInv c ℓ E = bcBogEdgeMap cInv ℓ⁻¹ E.symm := by
    funext y
    simp only [bcBogEdgeMapInv, bcBogEdgeMap, map_smul, map_sub]
    rw [smul_sub]
    simp only [cInv]
    abel
  have hWback (x : GKEK.Pos d) :
      (ℓ⁻¹)⁻¹ • E (W1 (bcBogEdgeMap cInv ℓ⁻¹ E.symm x)) = W x := by
    simp only [W1]
    rw [← hInvMap, bcBogEdgeMapInv_map c ℓ hℓ E x]
    simp [map_smul, smul_smul, hℓ.ne']
  have hDWback (i j : Fin d) (x : GKEK.Pos d) :
      (∑ a : Fin d, (E.symm (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, DW1 a b (bcBogEdgeMap cInv ℓ⁻¹ E.symm x) *
          (E.symm (EuclideanSpace.single j 1)) b) = DW i j x := by
    simp only [DW1]
    rw [← hInvMap, bcBogEdgeMapInv_map c ℓ hℓ E x]
    have hcoeff (p q : Fin d) :
        (E.symm (EuclideanSpace.single p 1)) q =
          (E (EuclideanSpace.single q 1)) p := by
      rw [bcBog_symm_coord]
      simp [EuclideanSpace.single]
    simpa only [hcoeff] using
      (bcBog_DW_recover E (fun a b => DW a b x) i j).symm
  have hWback' (x : GKEK.Pos d) :
      (ℓ⁻¹)⁻¹ • E.symm.symm (W1 (bcBogEdgeMap cInv ℓ⁻¹ E.symm x)) = W x := by
    simpa only [LinearIsometryEquiv.symm_symm] using hWback x
  constructor
  · rintro ⟨hW, hDW, hweak⟩
    have hmem := (bcBog_ambient_memLp_rescale c ℓ hℓ E W DW).mp ⟨hW, hDW⟩
    exact ⟨hmem.1, hmem.2,
      bcBog_ambient_weak_forward c ℓ hℓ E W DW hW hDW hweak⟩
  · rintro ⟨hW1, hDW1, hweak1⟩
    have hmem := (bcBog_ambient_memLp_rescale c ℓ hℓ E W DW).mpr ⟨hW1, hDW1⟩
    have hback := bcBog_ambient_weak_forward cInv ℓ⁻¹ hℓInv E.symm W1 DW1
      hW1 hDW1 hweak1
    have hweak : ∀ i j (φ : GKEK.Pos d → ℝ), ContDiff ℝ ∞ φ →
        HasCompactSupport φ →
        ∫ x, W x i * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
          -∫ x, DW i j x * φ x ∂volume := by
      intro i j φ hφ hφc
      simpa only [hWback', hDWback] using hback i j φ hφ hφc
    exact ⟨hmem.1, hmem.2, hweak⟩

private theorem bcBog_derivative_L2_rescale_univ {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (DW : Fin d → Fin d → GKEK.Pos d → ℝ) :
    eLpNorm
      (fun x => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j x) ^ 2))
      2 volume = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
        eLpNorm
          (fun X => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
            ((∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
              ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) *
                (E (EuclideanSpace.single j 1)) b) : ℝ) ^ 2))
          2 volume := by
  let F := fun x => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j x) ^ 2)
  let F₁ := fun X => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
    ((∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
      ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) *
        (E (EuclideanSpace.single j 1)) b) : ℝ) ^ 2)
  have hpoint (X : GKEK.Pos d) : F₁ X = F (bcBogEdgeMap c ℓ E X) := by
    simpa [F, F₁] using bcBog_frobenius_conjugation E
      (fun a b => DW a b (bcBogEdgeMap c ℓ E X))
  have hscale := bcBog_scalar_L2_rescale_univ_all c ℓ hℓ E F
  calc
    eLpNorm (fun x => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j x) ^ 2))
        2 volume = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
          eLpNorm (fun X => F (bcBogEdgeMap c ℓ E X)) 2 volume := by
            simpa only [F] using hscale
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) * eLpNorm F₁ 2 volume := by
      congr 1
      exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun X => (hpoint X).symm)
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
        eLpNorm
          (fun X => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
            ((∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
              ∑ b : Fin d, DW a b (bcBogEdgeMap c ℓ E X) *
                (E (EuclideanSpace.single j 1)) b) : ℝ) ^ 2))
          2 volume := rfl


private theorem bcBog_vector_L2_rescale_univ {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (W : GKEK.Pos d → GKEK.Pos d) (hW : AEStronglyMeasurable W volume) :
    eLpNorm W 2 volume = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) *
      eLpNorm (fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))) 2 volume := by
  let W₁ := fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))
  have hQP := bcBogEdgeMap_quasiMeasurePreserving_global c ℓ hℓ E
  have hWcomp : AEStronglyMeasurable (fun X => W (bcBogEdgeMap c ℓ E X)) volume :=
    hW.comp_quasiMeasurePreserving hQP
  have hcont : Continuous (fun y : GKEK.Pos d => ℓ⁻¹ • E.symm y) :=
    (continuous_const_smul (ℓ⁻¹ : ℝ)).comp E.symm.continuous
  have hW₁ : AEStronglyMeasurable W₁ volume := hcont.comp_aestronglyMeasurable hWcomp
  have hscale := bcBog_scalar_L2_rescale_univ c ℓ hℓ E (fun x => ‖W x‖) hW.norm
  have hnorm₁ : (fun X => ‖W₁ X‖) =
      (ℓ⁻¹ • fun X => ‖W (bcBogEdgeMap c ℓ E X)‖) := by
    funext X
    change ‖ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ), E.symm.norm_map]
    rfl
  have hcoef : ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) * ENNReal.ofReal ℓ⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_add hℓ, Real.rpow_one]
    field_simp
  calc
    eLpNorm W 2 volume = eLpNorm (fun x => ‖W x‖) 2 volume :=
      (eLpNorm_norm W hW).symm
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
        eLpNorm (fun X => ‖W (bcBogEdgeMap c ℓ E X)‖) 2 volume := hscale
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) * eLpNorm W₁ 2 volume := by
      rw [← eLpNorm_norm W₁ hW₁, hnorm₁, eLpNorm_const_smul]
      rw [Real.eNorm_of_nonneg (inv_nonneg.mpr hℓ.le), ← mul_assoc, ← hcoef]
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) *
        eLpNorm (fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))) 2 volume := rfl

private theorem bcBog_vector_L2_rescale_univ_all {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (W : GKEK.Pos d → GKEK.Pos d) :
    eLpNorm W 2 volume = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) *
      eLpNorm (fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))) 2 volume := by
  let W₁ := fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))
  by_cases hW : AEStronglyMeasurable W volume
  · exact bcBog_vector_L2_rescale_univ c ℓ hℓ E W hW
  · have hW₁ : ¬AEStronglyMeasurable W₁ volume := by
      intro hW₁
      apply hW
      have hWcomp : AEStronglyMeasurable (fun X => W (bcBogEdgeMap c ℓ E X)) volume := by
        have hT : Continuous (fun y : GKEK.Pos d => ℓ • E y) :=
          (continuous_const_smul (ℓ : ℝ)).comp E.continuous
        have hcomp := hT.comp_aestronglyMeasurable hW₁
        have hEq : (fun X => W (bcBogEdgeMap c ℓ E X)) = fun X => ℓ • E (W₁ X) := by
          funext X
          simp [W₁, map_smul, smul_smul, mul_inv_cancel₀ hℓ.ne']
        rw [hEq]
        exact hcomp
      have hInv := bcBogEdgeMapInv_quasiMeasurePreserving_global c ℓ hℓ E
      have hpre := hWcomp.comp_quasiMeasurePreserving hInv
      simpa only [Function.comp_def, bcBogEdgeMapInv_map c ℓ hℓ E] using hpre
    rw [eLpNorm_of_not_aestronglyMeasurable hW,
      eLpNorm_of_not_aestronglyMeasurable hW₁]
    have hfactor : ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) ≠ 0 := by
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      exact Real.rpow_pos_of_pos hℓ _
    simp [hfactor]

private theorem bcBog_vector_L2_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (W : GKEK.Pos d → GKEK.Pos d)
    (hW : AEStronglyMeasurable W (volume.restrict
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2})) :
    eLpNorm W 2 (volume.restrict
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}) =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) *
        eLpNorm (fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))) 2
          (volume.restrict {x | ∀ i : Fin d, |x i| < 1 / 2}) := by
  let Q := {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ := {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}
  let W₁ := fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))
  have hQP := bcBogEdgeMap_quasiMeasurePreserving c ℓ hℓ E
  have hWcomp : AEStronglyMeasurable (fun X => W (bcBogEdgeMap c ℓ E X))
      (volume.restrict Q₁) := by
    exact hW.comp_quasiMeasurePreserving hQP
  have hcont : Continuous (fun y : GKEK.Pos d => ℓ⁻¹ • E.symm y) :=
    (continuous_const_smul (ℓ⁻¹ : ℝ)).comp E.symm.continuous
  have hW₁ : AEStronglyMeasurable W₁ (volume.restrict Q₁) := by
    exact hcont.comp_aestronglyMeasurable hWcomp
  have hscale := bcBog_scalar_L2_rescale c ℓ hℓ E (fun x => ‖W x‖) hW.norm
  have hnorm₁ : (fun X => ‖W₁ X‖) =
      (ℓ⁻¹ • fun X => ‖W (bcBogEdgeMap c ℓ E X)‖) := by
    funext X
    change ‖ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))‖ =
      ℓ⁻¹ * ‖W (bcBogEdgeMap c ℓ E X)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ), E.symm.norm_map]
  have hcoef : ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) * ENNReal.ofReal ℓ⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_add hℓ, Real.rpow_one]
    field_simp
  calc
    eLpNorm W 2 (volume.restrict Q) =
        eLpNorm (fun x => ‖W x‖) 2 (volume.restrict Q) :=
          (eLpNorm_norm W hW).symm
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
        eLpNorm (fun X => ‖W (bcBogEdgeMap c ℓ E X)‖) 2
          (volume.restrict Q₁) := hscale
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) *
        eLpNorm W₁ 2 (volume.restrict Q₁) := by
          rw [← eLpNorm_norm W₁ hW₁, hnorm₁, eLpNorm_const_smul]
          rw [Real.eNorm_of_nonneg (inv_nonneg.mpr hℓ.le), ← mul_assoc, ← hcoef]
    _ = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) *
        eLpNorm (fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))) 2
          (volume.restrict Q₁) := rfl

private theorem bcBog_vector_L2_rescale_all {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (W : GKEK.Pos d → GKEK.Pos d) :
    eLpNorm W 2 (volume.restrict
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}) =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) *
        eLpNorm (fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))) 2
          (volume.restrict {x | ∀ i : Fin d, |x i| < 1 / 2}) := by
  let Q := {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ := {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}
  let W₁ := fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))
  by_cases hW : AEStronglyMeasurable W (volume.restrict Q)
  · exact bcBog_vector_L2_rescale c ℓ hℓ E W hW
  · have hW₁ : ¬AEStronglyMeasurable W₁ (volume.restrict Q₁) := by
      intro hW₁
      apply hW
      have hWcomp : AEStronglyMeasurable (fun X => W (bcBogEdgeMap c ℓ E X))
          (volume.restrict Q₁) := by
        have hT : Continuous (fun y : GKEK.Pos d => ℓ • E y) :=
          (continuous_const_smul (ℓ : ℝ)).comp E.continuous
        have hcomp := hT.comp_aestronglyMeasurable hW₁
        have hEq : (fun X => W (bcBogEdgeMap c ℓ E X)) = fun X => ℓ • E (W₁ X) := by
          funext X
          simp [W₁, map_smul, smul_smul, mul_inv_cancel₀ hℓ.ne']
        rw [hEq]
        exact hcomp
      have hInv := bcBogEdgeMapInv_quasiMeasurePreserving c ℓ hℓ E
      have hpre := hWcomp.comp_quasiMeasurePreserving hInv
      simpa only [Function.comp_def, bcBogEdgeMapInv_map c ℓ hℓ E] using hpre
    rw [eLpNorm_of_not_aestronglyMeasurable hW,
      eLpNorm_of_not_aestronglyMeasurable hW₁]
    have hfactor : ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) ≠ 0 := by
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      exact Real.rpow_pos_of_pos hℓ _
    simp [hfactor]

private theorem bcBog_vector_Linfty_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (W : GKEK.Pos d → GKEK.Pos d) :
    eLpNorm W ⊤ (volume.restrict
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}) =
      ENNReal.ofReal ℓ *
        eLpNorm (fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))) ⊤
          (volume.restrict {x | ∀ i : Fin d, |x i| < 1 / 2}) := by
  let Q := {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ := {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}
  let W₁ := fun X => ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))
  have hQP := bcBogEdgeMap_quasiMeasurePreserving c ℓ hℓ E
  have hInv := bcBogEdgeMapInv_quasiMeasurePreserving c ℓ hℓ E
  by_cases hW : AEStronglyMeasurable W (volume.restrict Q)
  · have hWcomp : AEStronglyMeasurable (fun X => W (bcBogEdgeMap c ℓ E X))
        (volume.restrict Q₁) := hW.comp_quasiMeasurePreserving hQP
    have hcont : Continuous (fun y : GKEK.Pos d => ℓ⁻¹ • E.symm y) :=
      (continuous_const_smul (ℓ⁻¹ : ℝ)).comp E.symm.continuous
    have hW₁ : AEStronglyMeasurable W₁ (volume.restrict Q₁) :=
      hcont.comp_aestronglyMeasurable hWcomp
    have hessW : eLpNormEssSup (fun X => W (bcBogEdgeMap c ℓ E X))
          (volume.restrict Q₁) = eLpNormEssSup W (volume.restrict Q) := by
      apply le_antisymm
      · apply eLpNormEssSup_le_of_ae_eNorm_bound
        filter_upwards [hQP.ae (ae_le_eLpNormEssSup (f := W)
          (μ := volume.restrict Q))] with X hX
        exact hX
      · apply eLpNormEssSup_le_of_ae_eNorm_bound
        filter_upwards [hInv.ae (ae_le_eLpNormEssSup
          (f := fun X => W (bcBogEdgeMap c ℓ E X)) (μ := volume.restrict Q₁))]
          with x hx
        simpa only [bcBogEdgeMapInv_map c ℓ hℓ E] using hx
    have hess : eLpNormEssSup (fun X => ‖W (bcBogEdgeMap c ℓ E X)‖)
          (volume.restrict Q₁) =
        eLpNormEssSup (fun x => ‖W x‖) (volume.restrict Q) := by
      simpa [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_nnNorm] using hessW
    have hnorm : (fun X => ‖W₁ X‖) =
        (ℓ⁻¹ • fun X => ‖W (bcBogEdgeMap c ℓ E X)‖) := by
      funext X
      change ‖ℓ⁻¹ • E.symm (W (bcBogEdgeMap c ℓ E X))‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ), E.symm.norm_map]
      rfl
    rw [eLpNorm_exponent_top hW, eLpNorm_exponent_top hW₁]
    rw [show eLpNormEssSup W (volume.restrict Q) =
        eLpNormEssSup (fun x => ‖W x‖) (volume.restrict Q) by
          simp [eLpNormEssSup_eq_essSup_eNorm]]
    rw [show eLpNormEssSup W₁ (volume.restrict Q₁) =
        eLpNormEssSup (fun X => ‖W₁ X‖) (volume.restrict Q₁) by
          simp [eLpNormEssSup_eq_essSup_eNorm]]
    rw [hnorm, eLpNormEssSup_const_smul, hess]
    rw [Real.eNorm_of_nonneg (inv_nonneg.mpr hℓ.le)]
    have hfactor : ENNReal.ofReal ℓ * ENNReal.ofReal ℓ⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      simp [hℓ.ne']
    rw [← mul_assoc, hfactor]
    simp
  · have hW₁ : ¬AEStronglyMeasurable W₁ (volume.restrict Q₁) := by
      intro hW₁
      apply hW
      have hWcomp : AEStronglyMeasurable (fun X => W (bcBogEdgeMap c ℓ E X))
          (volume.restrict Q₁) := by
        have hT : Continuous (fun y : GKEK.Pos d => ℓ • E y) :=
          (continuous_const_smul (ℓ : ℝ)).comp E.continuous
        have hcomp := hT.comp_aestronglyMeasurable hW₁
        have hEq : (fun X => W (bcBogEdgeMap c ℓ E X)) = fun X => ℓ • E (W₁ X) := by
          funext X
          simp [W₁, map_smul, smul_smul, mul_inv_cancel₀ hℓ.ne']
        rw [hEq]
        exact hcomp
      have hpre := hWcomp.comp_quasiMeasurePreserving hInv
      simpa only [Function.comp_def, bcBogEdgeMapInv_map c ℓ hℓ E] using hpre
    rw [eLpNorm_of_not_aestronglyMeasurable hW,
      eLpNorm_of_not_aestronglyMeasurable hW₁]
    have hcoef : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.mpr hℓ).ne'
    simp [hcoef]

private theorem bcBog_profile_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (theta omegaProfile psi : GKEK.Pos d → ℝ)
    (hω_formula : omegaProfile = fun x => (2 / ℓ) ^ d * theta ((2 / ℓ) • E.symm (x - c)))
    (hψ_formula : psi = fun x => 2 ^ d * theta (2 • x)) (X : GKEK.Pos d) :
    omegaProfile (bcBogEdgeMap c ℓ E X) = ℓ ^ (-(d : ℝ)) * psi X := by
  simp only [hω_formula, hψ_formula]
  rw [bcBogEdgeMap_symm]
  have harg : (2 / ℓ) • (ℓ • X) = 2 • X := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2 X]
    rw [smul_smul]
    congr 1
    field_simp [hℓ.ne']
    norm_num
  have hpow : (2 / ℓ) ^ d = ℓ ^ (-(d : ℝ)) * (2 : ℝ) ^ d := by
    rw [div_pow, Real.rpow_neg hℓ.le, Real.rpow_natCast]
    field_simp [pow_ne_zero d hℓ.ne']
  rw [harg, hpow]
  ring

private theorem bcBog_rpow_rescale {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ℓ ^ (-(d : ℝ)) * ℓ = ℓ ^ (1 - (d : ℝ)) := by
  calc
    ℓ ^ (-(d : ℝ)) * ℓ = ℓ ^ (-(d : ℝ)) * ℓ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ℓ ^ (-(d : ℝ) + 1) := by rw [← Real.rpow_add hℓ]
    _ = ℓ ^ (1 - (d : ℝ)) := by congr 1; ring

private theorem bcBog_rpow_field_rescale {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) :
    (ℓ ^ d : ℝ) * ℓ ^ (1 - (d : ℝ)) = ℓ := by
  calc
    (ℓ ^ d : ℝ) * ℓ ^ (1 - (d : ℝ)) =
        ℓ ^ ((d : ℝ) + (1 - (d : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hℓ]
    _ = ℓ := by rw [show (d : ℝ) + (1 - (d : ℝ)) = 1 by ring, Real.rpow_one]

private theorem bcBogKernel_integrand_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (theta omegaProfile psi : GKEK.Pos d → ℝ)
    (hω_formula : omegaProfile = fun x => (2 / ℓ) ^ d * theta ((2 / ℓ) • E.symm (x - c)))
    (hψ_formula : psi = fun x => 2 ^ d * theta (2 • x))
    (X Y : GKEK.Pos d) {t : ℝ} :
    E.symm ((omegaProfile
      (bcBogEdgeMap c ℓ E Y + t⁻¹ • (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) *
        t ^ (-(d : ℝ))) • (t⁻¹ • (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y))) =
      ℓ ^ (1 - (d : ℝ)) •
        ((psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (X - Y))) := by
  rw [bcBogEdgeMap_segment, bcBog_profile_rescale c ℓ hℓ E theta omegaProfile psi
    hω_formula hψ_formula]
  rw [map_smul, map_smul, bcBogEdgeMap_sub]
  simp only [smul_smul]
  rw [← bcBog_rpow_rescale ℓ hℓ]
  module

private theorem bcBog_kernel_time_integrable {d : ℕ} (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hω_compact : HasCompactSupport omegaProfile)
    (x y : GKEK.Pos d) (hxy : x ≠ y) :
    IntegrableOn (fun t : ℝ =>
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y))) (Set.Ioo 0 1) volume := by
  obtain ⟨R, hR, hsupport⟩ := hω_compact.isCompact.isBounded.subset_ball_lt 0 0
  let δ : ℝ := ‖x - y‖
  let B : ℝ := R + ‖y‖ + 1
  let a : ℝ := min (δ / B) (1 / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min (div_pos hδ hB) (by norm_num)
  have haδ : a ≤ δ / B := min_le_left _ _
  have haone : a ≤ 1 / 2 := min_le_right _ _
  have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc a 1) :=
    continuousOn_id.inv₀ fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1)
  have hArg : ContinuousOn (fun t : ℝ => y + t⁻¹ • (x - y)) (Set.Icc a 1) := by
    exact continuousOn_const.add (hInv.smul continuousOn_const)
  have hProfile : ContinuousOn (fun t : ℝ =>
      omegaProfile (y + t⁻¹ • (x - y))) (Set.Icc a 1) := by
    exact hω_smooth.continuous.comp_continuousOn hArg
  have hPower : ContinuousOn (fun t : ℝ => t ^ (-(d : ℝ))) (Set.Icc a 1) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1))
  have hVec : ContinuousOn (fun t : ℝ => t⁻¹ • (x - y)) (Set.Icc a 1) :=
    hInv.smul continuousOn_const
  have hcont : ContinuousOn (fun t : ℝ =>
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y))) (Set.Icc a 1) :=
    (hProfile.mul hPower).smul hVec
  have hcompact : IsCompact (Set.Icc a 1) := isCompact_Icc
  have hint : IntegrableOn (fun t : ℝ =>
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y))) (Set.Icc a 1) volume :=
    hcont.integrableOn_compact hcompact
  apply hint.of_forall_sdiff_eq_zero measurableSet_Ioo
  intro t ht
  rcases ht with ⟨htIoo, htNotIcc⟩
  have htpos : 0 < t := htIoo.1
  have httop : t < 1 := htIoo.2
  have hta : t < a := by
    by_contra h
    have hat : a ≤ t := le_of_not_gt h
    exact htNotIcc ⟨hat, le_of_lt httop⟩
  by_cases hzero : omegaProfile (y + t⁻¹ • (x - y)) = 0
  · simp [hzero]
  · have htsupport : y + t⁻¹ • (x - y) ∈ tsupport omegaProfile := by
      apply subset_closure
      simpa [Function.mem_support] using hzero
    have hnorm : ‖y + t⁻¹ • (x - y)‖ < R := by
      have hball := hsupport htsupport
      simpa [Metric.mem_ball, dist_eq_norm] using hball
    have hdist : δ / t < B := by
      have hnormdiff : ‖(y + t⁻¹ • (x - y)) - y‖ = δ / t := by
        rw [show (y + t⁻¹ • (x - y)) - y = t⁻¹ • (x - y) by abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
        dsimp [δ]
        rw [div_eq_mul_inv]
        ring
      calc
        δ / t = ‖(y + t⁻¹ • (x - y)) - y‖ := hnormdiff.symm
        _ ≤ ‖y + t⁻¹ • (x - y)‖ + ‖y‖ := norm_sub_le _ _
        _ < B := by dsimp [B]; linarith
    have hratio : δ / B < t := by
      apply (div_lt_iff₀ hB).2
      have hmul := (div_lt_iff₀ htpos).1 hdist
      nlinarith
    have : t < δ / B := lt_of_lt_of_le hta haδ
    exact False.elim ((not_lt_of_ge hratio.le) this)

private theorem bcBog_truncated_kernel_time_integrable {d : ℕ}
    (omegaProfile : GKEK.Pos d → ℝ) (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (ε : ℝ) (hε : 0 < ε) (x y : GKEK.Pos d) :
    IntegrableOn (fun t : ℝ =>
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y))) (Set.Icc ε 1) volume := by
  have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc ε 1) :=
    continuousOn_id.inv₀ fun t ht => ne_of_gt (lt_of_lt_of_le hε ht.1)
  have hArg : ContinuousOn (fun t : ℝ => y + t⁻¹ • (x - y)) (Set.Icc ε 1) := by
    exact continuousOn_const.add (hInv.smul continuousOn_const)
  have hProfile : ContinuousOn (fun t : ℝ =>
      omegaProfile (y + t⁻¹ • (x - y))) (Set.Icc ε 1) :=
    hω_smooth.continuous.comp_continuousOn hArg
  have hPower : ContinuousOn (fun t : ℝ => t ^ (-(d : ℝ))) (Set.Icc ε 1) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hε ht.1))
  have hVec : ContinuousOn (fun t : ℝ => t⁻¹ • (x - y)) (Set.Icc ε 1) :=
    hInv.smul continuousOn_const
  have hcont : ContinuousOn (fun t : ℝ =>
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y))) (Set.Icc ε 1) :=
    (hProfile.mul hPower).smul hVec
  exact hcont.integrableOn_compact isCompact_Icc

private theorem bcBog_truncated_kernel_continuous {d : ℕ}
    (omegaProfile : GKEK.Pos d → ℝ) (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (ε : ℝ) (hε : 0 < ε) (x : GKEK.Pos d) :
    Continuous (fun y : GKEK.Pos d => if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) := by
  let τ : ℝ → ℝ := fun t => max t ε
  let K : GKEK.Pos d → ℝ → GKEK.Pos d := fun y t =>
    (omegaProfile (y + (τ t)⁻¹ • (x - y)) * (τ t) ^ (-(d : ℝ))) •
      ((τ t)⁻¹ • (x - y))
  have hτ : Continuous τ := continuous_id.max continuous_const
  have hτpos : ∀ t, τ t ≠ 0 := by
    intro t
    exact ne_of_gt (lt_of_lt_of_le hε (le_max_right t ε))
  have hτinv : Continuous (fun t => (τ t)⁻¹) := hτ.inv₀ hτpos
  have hτpow : Continuous (fun t => (τ t) ^ (-(d : ℝ))) :=
    hτ.rpow_const fun t => Or.inl (hτpos t)
  have hInv : Continuous (fun p : GKEK.Pos d × ℝ => (τ p.2)⁻¹) :=
    hτinv.comp continuous_snd
  have hPow : Continuous (fun p : GKEK.Pos d × ℝ => (τ p.2) ^ (-(d : ℝ))) :=
    hτpow.comp continuous_snd
  have hArg : Continuous (fun p : GKEK.Pos d × ℝ =>
      p.1 + (τ p.2)⁻¹ • (x - p.1)) := by
    fun_prop
  have hProfile : Continuous (fun p : GKEK.Pos d × ℝ =>
      omegaProfile (p.1 + (τ p.2)⁻¹ • (x - p.1))) :=
    hω_smooth.continuous.comp hArg
  have hScalar : Continuous (fun p : GKEK.Pos d × ℝ =>
      omegaProfile (p.1 + (τ p.2)⁻¹ • (x - p.1)) * (τ p.2) ^ (-(d : ℝ))) :=
    hProfile.mul hPow
  have hVec : Continuous (fun p : GKEK.Pos d × ℝ => (τ p.2)⁻¹ • (x - p.1)) := by
    exact hInv.smul (continuous_const.sub continuous_fst)
  have hK : Continuous K.uncurry := by
    exact hScalar.smul hVec
  have hparam : Continuous (fun y : GKEK.Pos d => ∫ t in Set.Icc ε 1, K y t ∂volume) :=
    continuous_parametric_integral_of_continuous hK isCompact_Icc
  have hEq (y : GKEK.Pos d) :
      (if x = y then 0 else
        ∫ t in Set.Icc ε 1,
          (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x - y)) ∂volume) =
      ∫ t in Set.Icc ε 1, K y t ∂volume := by
    by_cases hy : x = y
    · subst y
      simp [K]
    · rw [ite_eq_right hy]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp [K, τ, max_eq_left ht.1]
  have hfun : (fun y : GKEK.Pos d => if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) =
      fun y => ∫ t in Set.Icc ε 1, K y t ∂volume := by
    funext y
    exact hEq y
  rw [hfun]
  exact hparam

private theorem bcBog_edge_cube_bounded {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) :
    Bornology.IsBounded {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} := by
  refine (Metric.isBounded_iff_subset_closedBall c).2 ?_
  refine ⟨Real.sqrt (d : ℝ) * ℓ + 1, ?_⟩
  intro x hx
  have hsum : (∑ i : Fin d, ‖(E.symm (x - c)) i‖ ^ 2) ≤
      (d : ℝ) * (ℓ / 2) ^ 2 := by
    calc
      _ ≤ ∑ i : Fin d, (ℓ / 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Real.norm_eq_abs]
        have habs : |(E.symm (x - c)) i| ≤ ℓ / 2 := le_of_lt (hx i)
        have hfac : 0 ≤ (ℓ / 2 - |(E.symm (x - c)) i|) *
            (ℓ / 2 + |(E.symm (x - c)) i|) :=
          mul_nonneg (sub_nonneg.mpr habs) (add_nonneg (half_pos hℓ).le (abs_nonneg _))
        nlinarith [hfac, sq_abs ((E.symm (x - c)) i)]
      _ = (d : ℝ) * (ℓ / 2) ^ 2 := by simp
  have hnorm : ‖E.symm (x - c)‖ ≤ Real.sqrt (d : ℝ) * (ℓ / 2) := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · calc
        _ ≤ (d : ℝ) * (ℓ / 2) ^ 2 := hsum
        _ = (Real.sqrt (d : ℝ) * (ℓ / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hdist : dist x c ≤ Real.sqrt (d : ℝ) * ℓ + 1 := by
    rw [dist_eq_norm]
    calc
      ‖x - c‖ = ‖E.symm (x - c)‖ := (E.symm.norm_map _).symm
      _ ≤ Real.sqrt (d : ℝ) * (ℓ / 2) := hnorm
      _ ≤ Real.sqrt (d : ℝ) * ℓ + 1 := by
        nlinarith [Real.sqrt_nonneg (d : ℝ), hℓ]
  simpa [Metric.mem_closedBall] using hdist

set_option linter.style.haveILetI false in
private theorem bcBog_truncated_field_integrable {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (omegaProfile : GKEK.Pos d → ℝ) (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (ε : ℝ) (hε : 0 < ε) (f : GKEK.Pos d → ℝ)
    (hf : MemLp f 2 (volume.restrict
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2})) (x : GKEK.Pos d) :
    IntegrableOn (fun y => f y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume))
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} volume := by
  let Q : Set (GKEK.Pos d) :=
    {y | ∀ i : Fin d, |(E.symm (y - c)) i| < ℓ / 2}
  let K : GKEK.Pos d → GKEK.Pos d := fun y => if x = y then 0 else
    ∫ t in Set.Icc ε 1,
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y)) ∂volume
  have hQopen : IsOpen Q := by
    have hEq : Q = ⋂ i : Fin d,
        {y : GKEK.Pos d | |(E.symm (y - c)) i| < ℓ / 2} := by
      ext y
      simp [Q]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => by
      have hcoord : Continuous (fun y : GKEK.Pos d => (E.symm (y - c)) i) := by
        fun_prop
      exact isOpen_lt (continuous_abs.comp hcoord) continuous_const
  have hQbounded := bcBog_edge_cube_bounded c ℓ hℓ E
  have hQfinite : volume Q < ⊤ := hQbounded.measure_lt_top
  letI bcBogUnitCubeRescalingFiniteTruncatedCube :
      IsFiniteMeasure (volume.restrict Q) := by
    refine ⟨?_⟩
    simpa [Measure.restrict_apply_univ] using hQfinite
  have hfint : Integrable f (volume.restrict Q) := hf.integrable (by norm_num)
  have hKcont : Continuous K := by
    exact bcBog_truncated_kernel_continuous omegaProfile hω_smooth ε hε x
  have hQcompact : IsCompact (closure Q) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hQbounded.closure
  obtain ⟨C, hC⟩ := hQcompact.exists_bound_of_continuousOn hKcont.continuousOn
  let C' : ℝ := max C 0
  have hKtop : MemLp K ⊤ (volume.restrict Q) := by
    apply memLp_top_of_bound hKcont.aestronglyMeasurable C'
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with y hy
    exact (hC y (subset_closure hy)).trans (le_max_left C 0)
  change Integrable (fun y => f y • K y) (volume.restrict Q)
  exact hfint.smul_of_top_left hKtop

private theorem bcBog_kernel_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (theta omegaProfile psi : GKEK.Pos d → ℝ)
    (hω_formula : omegaProfile = fun x => (2 / ℓ) ^ d * theta ((2 / ℓ) • E.symm (x - c)))
    (hψ_formula : psi = fun x => 2 ^ d * theta (2 • x))
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hω_compact : HasCompactSupport omegaProfile)
    (hψ_smooth : ContDiff ℝ ∞ psi) (hψ_compact : HasCompactSupport psi)
    (X Y : GKEK.Pos d) :
    E.symm (bogovskiiKernel omegaProfile hω_smooth hω_compact
      (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y)) =
      ℓ ^ (1 - (d : ℝ)) • bogovskiiKernel psi hψ_smooth hψ_compact X Y := by
  by_cases hXY : X = Y
  · subst Y
    simp [bogovskiiKernel]
  · have hmap : bcBogEdgeMap c ℓ E X ≠ bcBogEdgeMap c ℓ E Y := by
      intro h
      apply hXY
      have hlin := congrArg (fun z => E.symm (z - c)) h
      have hsmul : ℓ • X = ℓ • Y := by simpa [bcBogEdgeMap] using hlin
      apply_fun fun z : GKEK.Pos d => ℓ⁻¹ • z at hsmul
      simpa [smul_smul, hℓ.ne'] using hsmul
    have hωint := bcBog_kernel_time_integrable omegaProfile hω_smooth hω_compact
      (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y) hmap
    have hψint := bcBog_kernel_time_integrable psi hψ_smooth hψ_compact X Y hXY
    simp only [bogovskiiKernel, hmap, hXY]
    calc
      E.symm (∫ t in Set.Ioo (0 : ℝ) 1,
          (omegaProfile (bcBogEdgeMap c ℓ E Y + t⁻¹ •
            (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) *
            t ^ (-(d : ℝ))) •
              (t⁻¹ • (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) ∂volume) =
          ∫ t in Set.Ioo (0 : ℝ) 1,
            E.symm ((omegaProfile (bcBogEdgeMap c ℓ E Y + t⁻¹ •
              (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) *
              t ^ (-(d : ℝ))) •
                (t⁻¹ • (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y))) ∂volume := by
          symm
          exact E.symm.toContinuousLinearMap.integral_comp_comm hωint
      _ = ∫ t in Set.Ioo (0 : ℝ) 1,
            ℓ ^ (1 - (d : ℝ)) •
              ((psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
                (t⁻¹ • (X - Y))) ∂volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          exact bcBogKernel_integrand_rescale c ℓ hℓ E theta omegaProfile psi
            hω_formula hψ_formula X Y
      _ = ℓ ^ (1 - (d : ℝ)) •
            ∫ t in Set.Ioo (0 : ℝ) 1,
              (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
                (t⁻¹ • (X - Y)) ∂volume := by
          exact hψint.integral_smul _

private theorem bcBog_truncated_kernel_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (theta omegaProfile psi : GKEK.Pos d → ℝ)
    (hω_formula : omegaProfile = fun x => (2 / ℓ) ^ d * theta ((2 / ℓ) • E.symm (x - c)))
    (hψ_formula : psi = fun x => 2 ^ d * theta (2 • x))
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hψ_smooth : ContDiff ℝ ∞ psi)
    (ε : ℝ) (hε : 0 < ε) (X Y : GKEK.Pos d) :
    E.symm (if bcBogEdgeMap c ℓ E X = bcBogEdgeMap c ℓ E Y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (bcBogEdgeMap c ℓ E Y + t⁻¹ •
          (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) *
          t ^ (-(d : ℝ))) •
            (t⁻¹ • (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) ∂volume) =
      ℓ ^ (1 - (d : ℝ)) • (if X = Y then 0 else
        ∫ t in Set.Icc ε 1,
          (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (X - Y)) ∂volume) := by
  by_cases hXY : X = Y
  · subst Y
    simp
  · have hmap : bcBogEdgeMap c ℓ E X ≠ bcBogEdgeMap c ℓ E Y := by
      intro h
      apply hXY
      have hlin := congrArg (fun z => E.symm (z - c)) h
      have hsmul : ℓ • X = ℓ • Y := by simpa [bcBogEdgeMap] using hlin
      apply_fun fun z : GKEK.Pos d => ℓ⁻¹ • z at hsmul
      simpa [smul_smul, hℓ.ne'] using hsmul
    have hωint := bcBog_truncated_kernel_time_integrable omegaProfile hω_smooth ε hε
      (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y)
    have hψint := bcBog_truncated_kernel_time_integrable psi hψ_smooth ε hε X Y
    simp only [hmap, hXY]
    calc
      E.symm (∫ t in Set.Icc ε 1,
          (omegaProfile (bcBogEdgeMap c ℓ E Y + t⁻¹ •
            (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) *
            t ^ (-(d : ℝ))) •
              (t⁻¹ • (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) ∂volume) =
          ∫ t in Set.Icc ε 1,
            E.symm ((omegaProfile (bcBogEdgeMap c ℓ E Y + t⁻¹ •
              (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) *
              t ^ (-(d : ℝ))) •
                (t⁻¹ • (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y))) ∂volume := by
          symm
          exact E.symm.toContinuousLinearMap.integral_comp_comm hωint
      _ = ∫ t in Set.Icc ε 1,
            ℓ ^ (1 - (d : ℝ)) •
              ((psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
                (t⁻¹ • (X - Y))) ∂volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
          exact bcBogKernel_integrand_rescale c ℓ hℓ E theta omegaProfile psi
            hω_formula hψ_formula X Y
      _ = ℓ ^ (1 - (d : ℝ)) •
            ∫ t in Set.Icc ε 1,
              (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
                (t⁻¹ • (X - Y)) ∂volume := by
          exact hψint.integral_smul _

private theorem bcBog_edge_integrand_scale_of_kernel_scale {d : ℕ} (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (f : ℝ) (v w : GKEK.Pos d)
    (hkernel : E.symm w = ℓ ^ (1 - (d : ℝ)) • v) :
    E.symm ((ℓ ^ d : ℝ) • (f • w)) = ℓ • (f • v) := by
  rw [map_smul, map_smul, hkernel]
  have hcoef : (ℓ ^ d : ℝ) * (f * ℓ ^ (1 - (d : ℝ))) = ℓ * f := by
    calc
      _ = f * ((ℓ ^ d : ℝ) * ℓ ^ (1 - (d : ℝ))) := by ring
      _ = f * ℓ := by rw [bcBog_rpow_field_rescale ℓ hℓ]
      _ = _ := by ring
  simp only [smul_smul]
  exact congrArg (fun r : ℝ => r • v) hcoef

private theorem bcBog_integrableOn_edgeMap_iff {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (g v : GKEK.Pos d → GKEK.Pos d)
    (hscale : ∀ Y, E.symm ((ℓ ^ d : ℝ) • g (bcBogEdgeMap c ℓ E Y)) = ℓ • v Y) :
    IntegrableOn g {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} volume ↔
      IntegrableOn v {x | ∀ i : Fin d, |x i| < 1 / 2} volume := by
  let Q := {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ := {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}
  have hQopen : IsOpen Q₁ := by
    have hEq : Q₁ = ⋂ i : Fin d, {x : GKEK.Pos d | |x i| < 1 / 2} := by
      ext x
      simp [Q₁]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))))
        continuous_const
  have hderiv : ∀ Y ∈ Q₁,
      HasFDerivWithinAt (bcBogEdgeMap c ℓ E) (ℓ • E.toContinuousLinearMap) Q₁ Y := by
    intro Y hY
    exact (bcBogEdgeMap_hasFDerivAt c ℓ E Y).hasFDerivWithinAt
  have hinj : InjOn (bcBogEdgeMap c ℓ E) Q₁ := by
    intro Y hY Z hZ hYZ
    have hlin := congrArg (fun z => E.symm (z - c)) hYZ
    have hsmul : ℓ • Y = ℓ • Z := by simpa [bcBogEdgeMap] using hlin
    apply_fun fun z : GKEK.Pos d => ℓ⁻¹ • z at hsmul
    simpa [smul_smul, hℓ.ne'] using hsmul
  have hchange := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hQopen.measurableSet hderiv hinj g
  rw [bcBogEdgeMap_image_cube c ℓ hℓ E] at hchange
  have hdetfun : (fun Y : GKEK.Pos d =>
      |(ℓ • E.toContinuousLinearMap).det| • g (bcBogEdgeMap c ℓ E Y)) =
      (fun Y => (ℓ ^ d : ℝ) • g (bcBogEdgeMap c ℓ E Y)) := by
    funext Y
    rw [bcBogEdgeMap_det ℓ hℓ E]
  rw [hdetfun] at hchange
  have hlinearIso :
      IntegrableOn (fun Y => E.symm ((ℓ ^ d : ℝ) • g (bcBogEdgeMap c ℓ E Y))) Q₁ volume ↔
        IntegrableOn (fun Y => (ℓ ^ d : ℝ) • g (bcBogEdgeMap c ℓ E Y)) Q₁ volume := by
    rw [IntegrableOn, IntegrableOn]
    exact E.symm.integrable_comp_iff
  have hcongr :
      IntegrableOn (fun Y => E.symm ((ℓ ^ d : ℝ) • g (bcBogEdgeMap c ℓ E Y))) Q₁ volume ↔
        IntegrableOn (fun Y => ℓ • v Y) Q₁ volume := by
    rw [IntegrableOn, IntegrableOn]
    exact integrable_congr (Filter.Eventually.of_forall hscale)
  have hsmul : IntegrableOn (fun Y => ℓ • v Y) Q₁ volume ↔ IntegrableOn v Q₁ volume := by
    rw [IntegrableOn, IntegrableOn]
    exact integrable_fun_smul_iff hℓ.ne' _
  simpa [Q, Q₁] using hchange.trans (hlinearIso.symm.trans (hcongr.trans hsmul))

private theorem bcBog_field_integrable_iff {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (theta omegaProfile psi : GKEK.Pos d → ℝ)
    (hω_formula : omegaProfile = fun x => (2 / ℓ) ^ d * theta ((2 / ℓ) • E.symm (x - c)))
    (hψ_formula : psi = fun x => 2 ^ d * theta (2 • x))
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hω_compact : HasCompactSupport omegaProfile)
    (hψ_smooth : ContDiff ℝ ∞ psi) (hψ_compact : HasCompactSupport psi)
    (f : GKEK.Pos d → ℝ) (X : GKEK.Pos d) :
    IntegrableOn (fun y => f y • bogovskiiKernel omegaProfile hω_smooth hω_compact
        (bcBogEdgeMap c ℓ E X) y)
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} volume ↔
    IntegrableOn (fun Y => f (bcBogEdgeMap c ℓ E Y) •
        bogovskiiKernel psi hψ_smooth hψ_compact X Y)
      {x | ∀ i : Fin d, |x i| < 1 / 2} volume := by
  let Q := {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ := {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}
  let F := fun Y => f (bcBogEdgeMap c ℓ E Y)
  have hQopen : IsOpen Q₁ := by
    have hEq : Q₁ = ⋂ i : Fin d, {x : GKEK.Pos d | |x i| < 1 / 2} := by
      ext x
      simp [Q₁]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))))
        continuous_const
  have hderiv : ∀ Y ∈ Q₁,
      HasFDerivWithinAt (bcBogEdgeMap c ℓ E) (ℓ • E.toContinuousLinearMap) Q₁ Y := by
    intro Y hY
    exact (bcBogEdgeMap_hasFDerivAt c ℓ E Y).hasFDerivWithinAt
  have hinj : InjOn (bcBogEdgeMap c ℓ E) Q₁ := by
    intro Y hY Z hZ hYZ
    have hlin := congrArg (fun z => E.symm (z - c)) hYZ
    have hsmul : ℓ • Y = ℓ • Z := by simpa [bcBogEdgeMap] using hlin
    apply_fun fun z : GKEK.Pos d => ℓ⁻¹ • z at hsmul
    simpa [smul_smul, hℓ.ne'] using hsmul
  have hchange := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hQopen.measurableSet hderiv hinj
    (fun y => f y • bogovskiiKernel omegaProfile hω_smooth hω_compact
      (bcBogEdgeMap c ℓ E X) y)
  rw [bcBogEdgeMap_image_cube c ℓ hℓ E] at hchange
  have hdetfun : (fun Y : GKEK.Pos d =>
      |(ℓ • E.toContinuousLinearMap).det| •
        (f (bcBogEdgeMap c ℓ E Y) •
          bogovskiiKernel omegaProfile hω_smooth hω_compact
            (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y))) =
      (fun Y => (ℓ ^ d : ℝ) •
        (f (bcBogEdgeMap c ℓ E Y) •
          bogovskiiKernel omegaProfile hω_smooth hω_compact
            (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y))) := by
    funext Y
    rw [bcBogEdgeMap_det ℓ hℓ E]
  rw [hdetfun] at hchange
  have hpoint (Y : GKEK.Pos d) :
      E.symm ((ℓ ^ d : ℝ) •
        (f (bcBogEdgeMap c ℓ E Y) •
          bogovskiiKernel omegaProfile hω_smooth hω_compact
            (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y))) =
        ℓ • (F Y • bogovskiiKernel psi hψ_smooth hψ_compact X Y) := by
    rw [map_smul, map_smul,
      bcBog_kernel_rescale c ℓ hℓ E theta omegaProfile psi
        hω_formula hψ_formula hω_smooth hω_compact hψ_smooth hψ_compact X Y]
    have hcoef' : (ℓ ^ d : ℝ) * (f (bcBogEdgeMap c ℓ E Y) *
        ℓ ^ (1 - (d : ℝ))) = ℓ * f (bcBogEdgeMap c ℓ E Y) := by
      calc
        _ = f (bcBogEdgeMap c ℓ E Y) *
            ((ℓ ^ d : ℝ) * ℓ ^ (1 - (d : ℝ))) := by ring
        _ = f (bcBogEdgeMap c ℓ E Y) * ℓ := by
          rw [bcBog_rpow_field_rescale ℓ hℓ]
        _ = _ := by ring
    simp only [smul_smul, F]
    exact congrArg (fun r : ℝ => r •
      bogovskiiKernel psi hψ_smooth hψ_compact X Y) hcoef'
  have hlinearIso :
      IntegrableOn (fun Y => E.symm ((ℓ ^ d : ℝ) •
          (f (bcBogEdgeMap c ℓ E Y) •
            bogovskiiKernel omegaProfile hω_smooth hω_compact
              (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y)))) Q₁ volume ↔
        IntegrableOn (fun Y => (ℓ ^ d : ℝ) •
          (f (bcBogEdgeMap c ℓ E Y) •
            bogovskiiKernel omegaProfile hω_smooth hω_compact
              (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y))) Q₁ volume := by
    rw [IntegrableOn, IntegrableOn]
    exact E.symm.integrable_comp_iff
  have hcongr :
      IntegrableOn (fun Y => E.symm ((ℓ ^ d : ℝ) •
          (f (bcBogEdgeMap c ℓ E Y) •
            bogovskiiKernel omegaProfile hω_smooth hω_compact
              (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y)))) Q₁ volume ↔
        IntegrableOn (fun Y => ℓ •
          (F Y • bogovskiiKernel psi hψ_smooth hψ_compact X Y)) Q₁ volume := by
    rw [IntegrableOn, IntegrableOn]
    exact integrable_congr (Filter.Eventually.of_forall hpoint)
  have hsmul :
      IntegrableOn (fun Y => ℓ • (F Y •
          bogovskiiKernel psi hψ_smooth hψ_compact X Y)) Q₁ volume ↔
        IntegrableOn (fun Y => F Y •
          bogovskiiKernel psi hψ_smooth hψ_compact X Y) Q₁ volume := by
    rw [IntegrableOn, IntegrableOn]
    exact integrable_fun_smul_iff hℓ.ne' _
  exact hchange.trans (hlinearIso.symm.trans (hcongr.trans hsmul))

private theorem bcBog_field_rescale_of_integrable {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (theta omegaProfile psi : GKEK.Pos d → ℝ)
    (hω_formula : omegaProfile = fun x => (2 / ℓ) ^ d * theta ((2 / ℓ) • E.symm (x - c)))
    (hψ_formula : psi = fun x => 2 ^ d * theta (2 • x))
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hω_compact : HasCompactSupport omegaProfile)
    (hψ_smooth : ContDiff ℝ ∞ psi) (hψ_compact : HasCompactSupport psi)
    (f : GKEK.Pos d → ℝ) (X : GKEK.Pos d)
    (hUnit : IntegrableOn (fun Y => f (bcBogEdgeMap c ℓ E Y) •
      bogovskiiKernel psi hψ_smooth hψ_compact X Y)
        {x | ∀ i : Fin d, |x i| < 1 / 2} volume) :
    E.symm (bogovskiiField {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
      omegaProfile hω_smooth hω_compact f (bcBogEdgeMap c ℓ E X)) =
      ℓ • bogovskiiField {x | ∀ i : Fin d, |x i| < 1 / 2}
        psi hψ_smooth hψ_compact (fun Y => f (bcBogEdgeMap c ℓ E Y)) X := by
  let Q := {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ := {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}
  let F := fun Y => f (bcBogEdgeMap c ℓ E Y)
  have hUnit' : IntegrableOn (fun Y => F Y •
      bogovskiiKernel psi hψ_smooth hψ_compact X Y) Q₁ volume := by
    simpa [F, Q₁] using hUnit
  have hPhys : IntegrableOn (fun y => f y •
      bogovskiiKernel omegaProfile hω_smooth hω_compact
        (bcBogEdgeMap c ℓ E X) y) Q volume :=
    (bcBog_field_integrable_iff c ℓ hℓ E theta omegaProfile psi
      hω_formula hψ_formula hω_smooth hω_compact hψ_smooth hψ_compact f X).2 hUnit'
  change E.symm (∫ y in Q,
      f y • bogovskiiKernel omegaProfile hω_smooth hω_compact
        (bcBogEdgeMap c ℓ E X) y ∂volume) =
    ℓ • ∫ Y in Q₁, F Y • bogovskiiKernel psi hψ_smooth hψ_compact X Y ∂volume
  calc
    E.symm (∫ y in Q,
        f y • bogovskiiKernel omegaProfile hω_smooth hω_compact
          (bcBogEdgeMap c ℓ E X) y ∂volume) =
        ∫ y in Q, E.symm (f y • bogovskiiKernel omegaProfile hω_smooth hω_compact
          (bcBogEdgeMap c ℓ E X) y) ∂volume := by
          symm
          exact E.symm.toLinearIsometry.integral_comp_comm _
    _ = ℓ ^ d • ∫ Y in Q₁,
          E.symm (f (bcBogEdgeMap c ℓ E Y) •
            bogovskiiKernel omegaProfile hω_smooth hω_compact
              (bcBogEdgeMap c ℓ E X) (bcBogEdgeMap c ℓ E Y)) ∂volume := by
          exact bcBogEdgeMap_integral_map c ℓ hℓ E _
    _ = ℓ ^ d • (ℓ ^ (1 - (d : ℝ)) •
          ∫ Y in Q₁, F Y • bogovskiiKernel psi hψ_smooth hψ_compact X Y ∂volume) := by
          congr 1
          rw [← integral_smul]
          apply integral_congr_ae
          filter_upwards with Y
          rw [map_smul, bcBog_kernel_rescale c ℓ hℓ E theta omegaProfile psi
            hω_formula hψ_formula hω_smooth hω_compact hψ_smooth hψ_compact X Y]
          simp only [F]
          module
    _ = ℓ • ∫ Y in Q₁,
          F Y • bogovskiiKernel psi hψ_smooth hψ_compact X Y ∂volume := by
          rw [smul_smul]
          rw [bcBog_rpow_field_rescale ℓ hℓ]

private theorem bcBog_truncated_field_rescale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (theta omegaProfile psi : GKEK.Pos d → ℝ)
    (hω_formula : omegaProfile = fun x => (2 / ℓ) ^ d * theta ((2 / ℓ) • E.symm (x - c)))
    (hψ_formula : psi = fun x => 2 ^ d * theta (2 • x))
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hψ_smooth : ContDiff ℝ ∞ psi)
    (ε : ℝ) (hε : 0 < ε)
    (f : GKEK.Pos d → ℝ)
    (hf : MemLp f 2 (volume.restrict
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}))
    (X : GKEK.Pos d) :
    E.symm (∫ y in {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2},
      f y • (if bcBogEdgeMap c ℓ E X = y then 0 else
        ∫ t in Set.Icc ε 1,
          (omegaProfile (y + t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) *
            t ^ (-(d : ℝ))) • (t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) ∂volume) ∂volume) =
      ℓ • ∫ Y in {x | ∀ i : Fin d, |x i| < 1 / 2},
        f (bcBogEdgeMap c ℓ E Y) •
          (if X = Y then 0 else
            ∫ t in Set.Icc ε 1,
              (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
                (t⁻¹ • (X - Y)) ∂volume) ∂volume := by
  let Q := {x : GKEK.Pos d | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ := {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}
  let F := fun Y => f (bcBogEdgeMap c ℓ E Y)
  have hphysInt := bcBog_truncated_field_integrable c ℓ hℓ E omegaProfile
    hω_smooth ε hε f (by simpa [Q] using hf) (bcBogEdgeMap c ℓ E X)
  let g : GKEK.Pos d → GKEK.Pos d := fun y => f y •
    (if bcBogEdgeMap c ℓ E X = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) *
          t ^ (-(d : ℝ))) • (t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) ∂volume)
  let v : GKEK.Pos d → GKEK.Pos d := fun Y => F Y •
    (if X = Y then 0 else
      ∫ t in Set.Icc ε 1,
        (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (X - Y)) ∂volume)
  have hscale : ∀ Y, E.symm ((ℓ ^ d : ℝ) • g (bcBogEdgeMap c ℓ E Y)) = ℓ • v Y := by
    intro Y
    apply bcBog_edge_integrand_scale_of_kernel_scale ℓ hℓ E (f (bcBogEdgeMap c ℓ E Y))
    exact bcBog_truncated_kernel_rescale c ℓ hℓ E theta omegaProfile psi
      hω_formula hψ_formula hω_smooth hψ_smooth ε hε X Y
  have hunitInt : IntegrableOn (fun Y => F Y • (if X = Y then 0 else
      ∫ t in Set.Icc ε 1,
        (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
      (t⁻¹ • (X - Y)) ∂volume)) Q₁ volume := by
    have hphys : IntegrableOn g Q volume := by
      simpa [g, Q] using hphysInt
    have hchange := bcBog_integrableOn_edgeMap_iff c ℓ hℓ E g v hscale
    have hunit : IntegrableOn v Q₁ volume := (by simpa [g, v, Q, Q₁] using hchange.1 hphys)
    simpa [v, Q₁] using hunit
  change E.symm (∫ y in Q, f y •
      (if bcBogEdgeMap c ℓ E X = y then 0 else
        ∫ t in Set.Icc ε 1,
          (omegaProfile (y + t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) *
            t ^ (-(d : ℝ))) • (t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) ∂volume) ∂volume) =
    ℓ • ∫ Y in Q₁, F Y •
      (if X = Y then 0 else
        ∫ t in Set.Icc ε 1,
          (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (X - Y)) ∂volume) ∂volume
  calc
    E.symm (∫ y in Q, f y •
        (if bcBogEdgeMap c ℓ E X = y then 0 else
          ∫ t in Set.Icc ε 1,
            (omegaProfile (y + t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) *
              t ^ (-(d : ℝ))) • (t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) ∂volume) ∂volume) =
        ∫ y in Q, E.symm (f y •
          (if bcBogEdgeMap c ℓ E X = y then 0 else
            ∫ t in Set.Icc ε 1,
              (omegaProfile (y + t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) *
                t ^ (-(d : ℝ))) • (t⁻¹ • (bcBogEdgeMap c ℓ E X - y)) ∂volume)) ∂volume := by
          symm
          exact E.symm.toContinuousLinearMap.integral_comp_comm hphysInt
    _ = ℓ ^ d • ∫ Y in Q₁, E.symm (f (bcBogEdgeMap c ℓ E Y) •
          (if bcBogEdgeMap c ℓ E X = bcBogEdgeMap c ℓ E Y then 0 else
            ∫ t in Set.Icc ε 1,
              (omegaProfile (bcBogEdgeMap c ℓ E Y + t⁻¹ •
                (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) *
                t ^ (-(d : ℝ))) •
                  (t⁻¹ • (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) ∂volume)) ∂volume := by
          exact bcBogEdgeMap_integral_map c ℓ hℓ E _
    _ = ℓ ^ d • (ℓ ^ (1 - (d : ℝ)) • ∫ Y in Q₁, F Y •
          (if X = Y then 0 else
            ∫ t in Set.Icc ε 1,
              (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
                (t⁻¹ • (X - Y)) ∂volume) ∂volume) := by
          congr 1
          calc
            ∫ Y in Q₁, E.symm (f (bcBogEdgeMap c ℓ E Y) •
                (if bcBogEdgeMap c ℓ E X = bcBogEdgeMap c ℓ E Y then 0 else
                  ∫ t in Set.Icc ε 1,
                    (omegaProfile (bcBogEdgeMap c ℓ E Y + t⁻¹ •
                      (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) *
                      t ^ (-(d : ℝ))) •
                        (t⁻¹ • (bcBogEdgeMap c ℓ E X - bcBogEdgeMap c ℓ E Y)) ∂volume)) ∂volume =
              ∫ Y in Q₁, ℓ ^ (1 - (d : ℝ)) • (F Y •
                  (if X = Y then 0 else
                    ∫ t in Set.Icc ε 1,
                      (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
                        (t⁻¹ • (X - Y)) ∂volume)) ∂volume := by
                apply integral_congr_ae
                filter_upwards with Y
                rw [map_smul, bcBog_truncated_kernel_rescale c ℓ hℓ E theta omegaProfile psi
                  hω_formula hψ_formula hω_smooth hψ_smooth ε hε X Y]
                simp only [F]
                module
            _ = ℓ ^ (1 - (d : ℝ)) • ∫ Y in Q₁, F Y •
                  (if X = Y then 0 else
                    ∫ t in Set.Icc ε 1,
                      (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
                        (t⁻¹ • (X - Y)) ∂volume) ∂volume :=
              hunitInt.integral_smul _
    _ = ℓ • ∫ Y in Q₁, F Y •
          (if X = Y then 0 else
            ∫ t in Set.Icc ε 1,
              (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) •
                (t⁻¹ • (X - Y)) ∂volume) ∂volume := by
          rw [smul_smul]
          rw [bcBog_rpow_field_rescale ℓ hℓ]

/-- The unit cube rescaling step in the proof of the Bogovskii right inverse on a cube: rescaling of
the Bogovskii kernel, field, and Sobolev data between a cube and its unit edge coordinates,
including the zero-trace and ambient weak-derivative characterizations. -/
theorem bc_bog_unit_cube_rescaling {d : ℕ} (_hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (theta : GKEK.Pos d → ℝ) (_hθ_smooth : ContDiff ℝ ∞ theta)
    (_hθ_compact : HasCompactSupport theta)
    (_hθ_support : tsupport theta ⊆ Metric.ball (0 : GKEK.Pos d) 1)
    (_hθ_unit : ∫ x, theta x ∂volume = 1)
    (omegaProfile psi : GKEK.Pos d → ℝ)
    (hω_formula : omegaProfile = fun x => (2 / ℓ) ^ d * theta ((2 / ℓ) • E.symm (x - c)))
    (hψ_formula : psi = fun x => 2 ^ d * theta (2 • x))
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hω_compact : HasCompactSupport omegaProfile)
    (hψ_smooth : ContDiff ℝ ∞ psi) (hψ_compact : HasCompactSupport psi)
    (f : GKEK.Pos d → ℝ)
    (hf : MemLp f 2 (volume.restrict
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}))
    (ε : ℝ) (hε : 0 < ε) (_hε_one : ε < 1) :
    let Q : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
    let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
    let edgeMap : GKEK.Pos d → GKEK.Pos d := fun X => c + E (ℓ • X)
    let F : GKEK.Pos d → ℝ := fun Y => f (edgeMap Y)
    let u : GKEK.Pos d → GKEK.Pos d :=
      GKEK.Internal.Wells.bogovskiiField Q omegaProfile hω_smooth hω_compact f
    let u₁ : GKEK.Pos d → GKEK.Pos d :=
      GKEK.Internal.Wells.bogovskiiField Q₁ psi hψ_smooth hψ_compact F
    let Gε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y =>
      if x = y then 0 else ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x - y)) ∂volume
    let G₁ε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun X Y =>
      if X = Y then 0 else ∫ t in Set.Icc ε 1,
        (psi (Y + t⁻¹ • (X - Y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (X - Y)) ∂volume
    let uε : GKEK.Pos d → GKEK.Pos d := fun x => ∫ y in Q, f y • Gε x y ∂volume
    let u₁ε : GKEK.Pos d → GKEK.Pos d := fun X => ∫ Y in Q₁, F Y • G₁ε X Y ∂volume
    (∀ X Y, E.symm (GKEK.Internal.Wells.bogovskiiKernel omegaProfile hω_smooth
        hω_compact (edgeMap X) (edgeMap Y)) =
      ℓ ^ (1 - (d : ℝ)) • GKEK.Internal.Wells.bogovskiiKernel psi hψ_smooth hψ_compact X Y) ∧
    (∀ X,
      (IntegrableOn (fun y => f y •
          GKEK.Internal.Wells.bogovskiiKernel omegaProfile hω_smooth hω_compact
            (edgeMap X) y) Q volume ↔
        IntegrableOn (fun Y => F Y •
          GKEK.Internal.Wells.bogovskiiKernel psi hψ_smooth hψ_compact X Y) Q₁ volume) ∧
      (IntegrableOn (fun Y => F Y •
          GKEK.Internal.Wells.bogovskiiKernel psi hψ_smooth hψ_compact X Y) Q₁ volume →
        E.symm (u (edgeMap X)) = ℓ • u₁ X)) ∧
    (∀ X Y, E.symm (Gε (edgeMap X) (edgeMap Y)) = ℓ ^ (1 - (d : ℝ)) • G₁ε X Y) ∧
    (∀ X, E.symm (uε (edgeMap X)) = ℓ • u₁ε X) ∧
    eLpNorm f 2 (volume.restrict Q) =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) * eLpNorm F 2 (volume.restrict Q₁) ∧
    (∀ (W : GKEK.Pos d → GKEK.Pos d)
        (DW : Fin d → Fin d → GKEK.Pos d → ℝ),
      let W₁ : GKEK.Pos d → GKEK.Pos d := fun X => ℓ⁻¹ • E.symm (W (edgeMap X))
      let DW₁ : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j X =>
        ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
          ∑ b : Fin d, DW a b (edgeMap X) * (E (EuclideanSpace.single j 1)) b
      (GKEK.Internal.Wells.HasH01Closure Q W DW ↔
        GKEK.Internal.Wells.HasH01Closure Q₁ W₁ DW₁) ∧
      eLpNorm W 2 (volume.restrict Q) =
        ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) * eLpNorm W₁ 2
          (volume.restrict Q₁) ∧
      let ambientH1 :
          (GKEK.Pos d → GKEK.Pos d) →
            (Fin d → Fin d → GKEK.Pos d → ℝ) → Prop := fun V DV =>
          (∀ i, MemLp (fun x => V x i) (2 : ℝ≥0∞) volume) ∧
          (∀ i j, MemLp (DV i j) (2 : ℝ≥0∞) volume) ∧
          (∀ i j (φ : GKEK.Pos d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            ∫ x, V x i * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
              -∫ x, DV i j x * φ x ∂volume);
      (ambientH1 W DW ↔ ambientH1 W₁ DW₁) ∧
      eLpNorm W 2 volume = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2 + 1)) *
        eLpNorm W₁ 2 volume ∧
      eLpNorm
        (fun x => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j x) ^ 2))
        2 volume = ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) *
          eLpNorm
            (fun X => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW₁ i j X) ^ 2))
            2 volume ∧
      eLpNorm W ⊤ (volume.restrict Q) = ENNReal.ofReal ℓ *
        eLpNorm W₁ ⊤ (volume.restrict Q₁)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    exact bcBog_kernel_rescale c ℓ hℓ E theta omegaProfile psi hω_formula hψ_formula
      hω_smooth hω_compact hψ_smooth hψ_compact X Y
  · intro X
    refine ⟨bcBog_field_integrable_iff c ℓ hℓ E theta omegaProfile psi
      hω_formula hψ_formula hω_smooth hω_compact hψ_smooth hψ_compact f X, ?_⟩
    intro hUnit
    exact bcBog_field_rescale_of_integrable c ℓ hℓ E theta omegaProfile psi
      hω_formula hψ_formula hω_smooth hω_compact hψ_smooth hψ_compact f X hUnit
  · intro X Y
    exact bcBog_truncated_kernel_rescale c ℓ hℓ E theta omegaProfile psi
      hω_formula hψ_formula hω_smooth hψ_smooth ε hε X Y
  · intro X
    exact bcBog_truncated_field_rescale c ℓ hℓ E theta omegaProfile psi
      hω_formula hψ_formula hω_smooth hψ_smooth ε hε f hf X
  · exact bcBog_scalar_L2_rescale c ℓ hℓ E f hf.aestronglyMeasurable
  · intro W DW
    refine ⟨bc_bog_hasH01Closure_unit_cube_rescale c ℓ hℓ E W DW,
      bcBog_vector_L2_rescale_all c ℓ hℓ E W,
      ?_,
      bcBog_vector_L2_rescale_univ_all c ℓ hℓ E W,
      bcBog_derivative_L2_rescale_univ c ℓ hℓ E DW,
      bcBog_vector_Linfty_rescale c ℓ hℓ E W⟩
    simpa only [bcBogAmbientH1, bcBogEdgeMap] using
      bcBog_ambientH1_rescale c ℓ hℓ E W DW

end GKEK.Internal.Wells
