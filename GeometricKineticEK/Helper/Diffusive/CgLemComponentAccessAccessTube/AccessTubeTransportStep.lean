/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Rank-one transport update for access tubes
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

private noncomputable def accessTubeTransportStepMap {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x y : F) : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F +
    (((‖x‖ ^ 2)⁻¹ • innerSL ℝ x).smulRight (y - x))

/-- The access tube step in the proof of Lemma (cg:lem:component-access): a continuous rank-one
update transports one nonzero vector to a nearby vector and remains invertible. -/
theorem accessTubeTransportStep {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ T : F × F → F →L[ℝ] F,
      ContinuousOn T {p | p.1 ≠ 0} ∧
      (∀ x ≠ (0 : F), T (x, x) = ContinuousLinearMap.id ℝ F) ∧
      (∀ x ≠ (0 : F), ∀ y, T (x, y) x = y) ∧
      (∀ x y : F, ‖y - x‖ < ‖x‖ → Function.Bijective (T (x, y))) := by
  refine ⟨fun p => accessTubeTransportStepMap p.1 p.2, ?_, ?_, ?_, ?_⟩
  · let D : Set (F × F) := {p | p.1 ≠ 0}
    have hden : Continuous (fun p : F × F => ‖p.1‖ ^ 2) := by fun_prop
    have hden_ne : ∀ p ∈ D, ‖p.1‖ ^ 2 ≠ 0 := by
      rintro ⟨x, y⟩ hx
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have hinv : ContinuousOn (fun p : F × F => (‖p.1‖ ^ 2)⁻¹) D :=
      hden.continuousOn.inv₀ hden_ne
    have hinner : Continuous (fun p : F × F => innerSL ℝ p.1) :=
      (innerSL ℝ).continuous.comp continuous_fst
    have hfirst : ContinuousOn
        (fun p : F × F => (‖p.1‖ ^ 2)⁻¹ • innerSL ℝ p.1) D :=
      hinv.smul hinner.continuousOn
    have hsecond : ContinuousOn (fun p : F × F => p.2 - p.1) D := by
      fun_prop
    have hpair : ContinuousOn
        (fun p : F × F => ((‖p.1‖ ^ 2)⁻¹ • innerSL ℝ p.1, p.2 - p.1)) D :=
      hfirst.prodMk hsecond
    have hsmul : Continuous
        (fun p : (F →L[ℝ] ℝ) × F => p.1.smulRight p.2) :=
      (ContinuousLinearMap.smulRightL ℝ F F).continuous₂
    have hupdate : ContinuousOn
        (fun p : F × F => ((‖p.1‖ ^ 2)⁻¹ • innerSL ℝ p.1).smulRight (p.2 - p.1)) D :=
      hsmul.comp_continuousOn hpair
    have hT : ContinuousOn
        (fun p : F × F => accessTubeTransportStepMap p.1 p.2) D := by
      change ContinuousOn
        (fun p : F × F => ContinuousLinearMap.id ℝ F +
          ((‖p.1‖ ^ 2)⁻¹ • innerSL ℝ p.1).smulRight (p.2 - p.1)) D
      exact continuousOn_const.add hupdate
    simpa [D] using hT
  · intro x hx
    simp [accessTubeTransportStepMap]
  · intro x hx y
    have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    simp [accessTubeTransportStepMap, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, hx2]
  · intro x y hxy
    let K : F →L[ℝ] F := ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x).smulRight (y - x)
    have hx0 : x ≠ 0 := by
      intro hx
      subst x
      have hxy0 : ‖y‖ < 0 := by simpa using hxy
      exact (not_lt_of_ge (norm_nonneg y)) hxy0
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hKnorm : ‖K‖ = ‖y - x‖ / ‖x‖ := by
      calc
        ‖K‖ = ‖(‖x‖ ^ 2)⁻¹ • innerSL ℝ x‖ * ‖y - x‖ := by
          change ‖((‖x‖ ^ 2)⁻¹ • innerSL ℝ x).smulRight (y - x)‖ = _
          rw [ContinuousLinearMap.norm_smulRight_apply]
        _ = ((‖x‖ ^ 2)⁻¹) * ‖x‖ * ‖y - x‖ := by
          rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖x‖))]
        _ = ‖y - x‖ / ‖x‖ := by
          have hxnorm : ‖x‖ ≠ 0 := ne_of_gt hxpos
          field_simp
    have hKlt : ‖K‖ < 1 := by
      rw [hKnorm]
      exact (div_lt_one hxpos).2 hxy
    have hinj : Function.Injective (ContinuousLinearMap.id ℝ F + K) := by
      intro u v huv
      have hzero : (ContinuousLinearMap.id ℝ F + K) (u - v) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr huv
      have hsum : (u - v) + K (u - v) = 0 := by
        simpa using hzero
      have hrel : u - v = -K (u - v) := by
        calc
          u - v = ((u - v) + K (u - v)) - K (u - v) := by abel
          _ = -K (u - v) := by rw [hsum]; simp
      have hnormeq : ‖u - v‖ = ‖K (u - v)‖ := by
        calc
          ‖u - v‖ = ‖-K (u - v)‖ := congrArg norm hrel
          _ = ‖K (u - v)‖ := norm_neg _
      have hnormle : ‖u - v‖ ≤ ‖K‖ * ‖u - v‖ := by
        calc
          ‖u - v‖ = ‖K (u - v)‖ := hnormeq
          _ ≤ ‖K‖ * ‖u - v‖ := K.le_opNorm (u - v)
      have hnormzero : ‖u - v‖ = 0 := by
        by_contra hn
        have hpos : 0 < ‖u - v‖ := lt_of_le_of_ne' (norm_nonneg _) hn
        have hstrict := mul_lt_mul_of_pos_right hKlt hpos
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hnormzero)
    have hsurj : Function.Surjective ((ContinuousLinearMap.id ℝ F + K).toLinearMap) :=
      LinearMap.surjective_of_injective hinj
    have hbij : Function.Bijective (ContinuousLinearMap.id ℝ F + K) :=
      ⟨hinj, hsurj⟩
    simpa [accessTubeTransportStepMap, K] using hbij

end GKEK.Internal.Diffusive

