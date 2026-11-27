/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.MemLpFromMajorant

import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Uniform spatial jet bounds for mollified time slices
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Convolution ENNReal

namespace GKEK.Internal.Cauchy

private instance instCauchyMollifiedEndpointsSliceJetBoundsPhaseVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private theorem mollifiedEndpointsSliceBounds {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (hbound : ∀ᵐ y ∂volume, ‖f y‖ ≤ M) :
    ∀ x : Phase d,
      ‖phaseMollify φ δ f x‖ ≤ M * (∫ y, ‖phaseMollifier φ δ y‖ ∂volume) ∧
        ‖fderiv ℝ (phaseMollify φ δ f) x‖ +
          ‖iteratedFDeriv ℝ 2 (phaseMollify φ δ f) x‖ ≤
            M * ((∫ y, ‖iteratedFDeriv ℝ 1 (phaseMollifier φ δ) y‖ ∂volume) +
              ∫ y, ‖iteratedFDeriv ℝ 2 (phaseMollifier φ δ) y‖ ∂volume) := by
  classical
  let k : Phase d → ℝ := phaseMollifier φ δ
  let J₁ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Phase d) ℝ :=
    iteratedFDeriv ℝ 1 k
  let J₂ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    iteratedFDeriv ℝ 2 k
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let L₁ : ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Phase d) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Phase d) ℝ :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 1 => Phase d) ℝ ℝ).comp L
  let L₂ : ℝ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 2 => Phase d) ℝ ℝ).comp L
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hk : ContDiff ℝ ∞ k := by
    simpa [k] using hkernel.1.1
  have hkc : HasCompactSupport k := by
    simpa [k] using hkernel.1.2
  have hJ₁c : Continuous J₁ := by
    exact hk.continuous_iteratedFDeriv (by norm_num)
  have hJ₂c : Continuous J₂ := by
    exact hk.continuous_iteratedFDeriv (by norm_num)
  have hJ₁k : HasCompactSupport J₁ := by
    exact hkc.iteratedFDeriv 1
  have hJ₂k : HasCompactSupport J₂ := by
    exact hkc.iteratedFDeriv 2
  have hJ₁i : Integrable J₁ volume := hJ₁c.integrable_of_hasCompactSupport hJ₁k
  have hJ₂i : Integrable J₂ volume := hJ₂c.integrable_of_hasCompactSupport hJ₂k
  have hJ₁ni : Integrable (fun y => ‖J₁ y‖) volume := hJ₁i.norm
  have hJ₂ni : Integrable (fun y => ‖J₂ y‖) volume := hJ₂i.norm
  have hki : Integrable k volume := hk.continuous.integrable_of_hasCompactSupport hkc
  have hkni : Integrable (fun y => ‖k y‖) volume := hki.norm
  have hfTop : MemLp f (⊤ : ℝ≥0∞) volume := memLp_top_of_bound hf M hbound
  have hfLoc : LocallyIntegrable f volume := hfTop.locallyIntegrable le_top
  have hconv : phaseMollify φ δ f = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k := by
    funext x
    rfl
  have hL₁ : ∀ a B, L₁ a B = a • B := by
    intro a B
    ext m
    simp [L₁, L]
  have hL₂ : ∀ a B, L₂ a B = a • B := by
    intro a B
    ext m
    simp [L₂, L]
  have hjet₁ : iteratedFDeriv ℝ 1 (phaseMollify φ δ f) =
      f ⋆[L₁, volume] J₁ := by
    rw [hconv]
    exact hkc.iteratedFDeriv_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hfLoc hk (n := 1) (by norm_num)
  have hjet₂ : iteratedFDeriv ℝ 2 (phaseMollify φ δ f) =
      f ⋆[L₂, volume] J₂ := by
    rw [hconv]
    exact hkc.iteratedFDeriv_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hfLoc hk (n := 2) (by norm_num)
  intro x
  have hzero : ‖phaseMollify φ δ f x‖ ≤ M * (∫ y, ‖k y‖ ∂volume) := by
    rw [phaseMollify]
    have hshiftNorm : Integrable (fun y => ‖k (x-y)‖) volume :=
      (hkni.comp_sub_left x)
    have hdom : ∀ᵐ y ∂volume, ‖f y * k (x-y)‖ ≤ M * ‖k (x-y)‖ := by
      filter_upwards [hbound] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    calc
      _ ≤ ∫ y, M * ‖k (x-y)‖ ∂volume :=
        norm_integral_le_of_norm_le (hshiftNorm.const_mul M) hdom
      _ = M * (∫ y, ‖k (x-y)‖ ∂volume) := by rw [integral_const_mul]
      _ = M * (∫ y, ‖k y‖ ∂volume) := by
        congr 1
        exact integral_sub_left_eq_self (fun y : Phase d => ‖k y‖) volume x
  have hjet₁_formula : iteratedFDeriv ℝ 1 (phaseMollify φ δ f) x =
      ∫ y, f y • J₁ (x-y) ∂volume := by
    calc
      _ = (f ⋆[L₁, volume] J₁) x := by rw [hjet₁]
      _ = ∫ y, L₁ (f y) (J₁ (x-y)) ∂volume := by rw [convolution_def]
      _ = ∫ y, f y • J₁ (x-y) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        exact hL₁ (f y) (J₁ (x-y))
  have hjet₂_formula : iteratedFDeriv ℝ 2 (phaseMollify φ δ f) x =
      ∫ y, f y • J₂ (x-y) ∂volume := by
    calc
      _ = (f ⋆[L₂, volume] J₂) x := by rw [hjet₂]
      _ = ∫ y, L₂ (f y) (J₂ (x-y)) ∂volume := by rw [convolution_def]
      _ = ∫ y, f y • J₂ (x-y) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        exact hL₂ (f y) (J₂ (x-y))
  have hjet₁_bound : ‖iteratedFDeriv ℝ 1 (phaseMollify φ δ f) x‖ ≤
      M * (∫ y, ‖J₁ y‖ ∂volume) := by
    have hshiftNorm : Integrable (fun y => ‖J₁ (x-y)‖) volume :=
      (hJ₁ni.comp_sub_left x)
    have hdom : ∀ᵐ y ∂volume,
        ‖f y • J₁ (x-y)‖ ≤ M * ‖J₁ (x-y)‖ := by
      filter_upwards [hbound] with y hy
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    calc
      _ = ‖∫ y, f y • J₁ (x-y) ∂volume‖ := by rw [hjet₁_formula]
      _ ≤ ∫ y, M * ‖J₁ (x-y)‖ ∂volume :=
        norm_integral_le_of_norm_le (hshiftNorm.const_mul M) hdom
      _ = M * (∫ y, ‖J₁ (x-y)‖ ∂volume) := by rw [integral_const_mul]
      _ = M * (∫ y, ‖J₁ y‖ ∂volume) := by
        congr 1
        exact integral_sub_left_eq_self (fun y : Phase d => ‖J₁ y‖) volume x
  have hjet₂_bound : ‖iteratedFDeriv ℝ 2 (phaseMollify φ δ f) x‖ ≤
      M * (∫ y, ‖J₂ y‖ ∂volume) := by
    have hshiftNorm : Integrable (fun y => ‖J₂ (x-y)‖) volume :=
      (hJ₂ni.comp_sub_left x)
    have hdom : ∀ᵐ y ∂volume,
        ‖f y • J₂ (x-y)‖ ≤ M * ‖J₂ (x-y)‖ := by
      filter_upwards [hbound] with y hy
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    calc
      _ = ‖∫ y, f y • J₂ (x-y) ∂volume‖ := by rw [hjet₂_formula]
      _ ≤ ∫ y, M * ‖J₂ (x-y)‖ ∂volume :=
        norm_integral_le_of_norm_le (hshiftNorm.const_mul M) hdom
      _ = M * (∫ y, ‖J₂ (x-y)‖ ∂volume) := by rw [integral_const_mul]
      _ = M * (∫ y, ‖J₂ y‖ ∂volume) := by
        congr 1
        exact integral_sub_left_eq_self (fun y : Phase d => ‖J₂ y‖) volume x
  constructor
  · exact hzero
  · rw [← norm_iteratedFDeriv_one]
    calc
      _ ≤ M * (∫ y, ‖J₁ y‖ ∂volume) + M * (∫ y, ‖J₂ y‖ ∂volume) :=
        add_le_add hjet₁_bound hjet₂_bound
      _ = M * ((∫ y, ‖J₁ y‖ ∂volume) + ∫ y, ‖J₂ y‖ ∂volume) := by ring

-- The named local instance keeps the compact time restriction finite for the majorant lemma.
set_option linter.style.haveILetI false in
/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the mollified
slices have a uniform local `L²` bound and uniform first and second spatial jet bounds for almost
every time. -/
theorem mollifiedEndpointsSliceJetBounds {d : ℕ} (T : ℝ) (u : ℝ → Phase d → ℝ)
    (hu : EssentiallyBoundedOn volume (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (Function.uncurry u)) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (K : Set (Phase d)) (hK : IsCompact K)
    (v : ℝ × Phase d → ℝ) (hv : Measurable v)
    (hslice : ∀ t ∈ Ioo 0 T, ∀ x, v (t, x) = phaseMollify φ δ (u t) x) :
    MemLp v 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x ∈ K,
        ‖fderiv ℝ (fun y => v (t,y)) x‖ +
          ‖iteratedFDeriv ℝ 2 (fun y => v (t,y)) x‖ ≤ C := by
  classical
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μStrip : Measure (ℝ × Phase d) :=
    (volume : Measure (ℝ × Phase d)).restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
  let M : ℝ := lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
    ((volume.restrict (Icc 0 T)).prod (volume : Measure (Phase d)))
  have hbase : (volume.restrict (Icc 0 T)).prod (volume : Measure (Phase d)) = μStrip := by
    dsimp [μStrip]
    rw [Measure.restrict_prod_eq_prod_univ]
    rw [← Measure.volume_eq_prod ℝ (Phase d)]
  have hu' : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure (Phase d))) := by
    rw [hbase]
    exact hu
  have hMbound : ∀ᵐ z ∂((volume.restrict (Icc 0 T)).prod volume),
      ‖u z.1 z.2‖ ≤ M := by
    simpa [M, Function.uncurry] using ae_le_lpNorm_exponent_top hu'
  have hSliceBoundIcc : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ᵐ y ∂volume, ‖u t y‖ ≤ M := Measure.ae_ae_of_ae_prod hMbound
  have hSliceBound : ∀ᵐ t ∂μT, ∀ᵐ y ∂volume, ‖u t y‖ ≤ M := by
    exact MeasureTheory.ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self) le_rfl)
      hSliceBoundIcc
  have hSliceMeasIcc : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      AEStronglyMeasurable (fun y => u t y) volume := by
    exact hu'.aestronglyMeasurable.prodMk_left
  have hSliceMeas : ∀ᵐ t ∂μT, AEStronglyMeasurable (fun y => u t y) volume := by
    exact MeasureTheory.ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self) le_rfl)
      hSliceMeasIcc
  let k : Phase d → ℝ := phaseMollifier φ δ
  let J₁ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Phase d) ℝ :=
    iteratedFDeriv ℝ 1 k
  let J₂ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    iteratedFDeriv ℝ 2 k
  let B₀ : ℝ := M * (∫ y, ‖k y‖ ∂volume)
  let C : ℝ := M * ((∫ y, ‖J₁ y‖ ∂volume) + ∫ y, ‖J₂ y‖ ∂volume)
  have hMnonneg : 0 ≤ M := by
    exact lpNorm_nonneg
  have hB₀nonneg : 0 ≤ B₀ := by
    apply mul_nonneg hMnonneg
    exact integral_nonneg fun _ => norm_nonneg _
  have hCnonneg : 0 ≤ C := by
    apply mul_nonneg hMnonneg
    apply add_nonneg
    · exact integral_nonneg fun _ => norm_nonneg _
    · exact integral_nonneg fun _ => norm_nonneg _
  have hGood : ∀ᵐ t ∂μT,
      (∀ x, ‖phaseMollify φ δ (u t) x‖ ≤ B₀) ∧
        ∀ x, ‖fderiv ℝ (fun y => phaseMollify φ δ (u t) y) x‖ +
          ‖iteratedFDeriv ℝ 2 (fun y => phaseMollify φ δ (u t) y) x‖ ≤ C := by
    filter_upwards [hSliceBound, hSliceMeas] with t hbound hmeas
    have hbound' : ∀ᵐ y ∂volume, ‖u t y‖ ≤ M := hbound
    have hsmoothBound := mollifiedEndpointsSliceBounds φ hφ δ (u t) hmeas M hbound'
    constructor
    · intro x
      simpa [B₀, k] using (hsmoothBound x).1
    · intro x
      simpa [C, J₁, J₂, k] using (hsmoothBound x).2
  have hBbound : ∀ᵐ t ∂μT, ∀ x ∈ K, ‖v (t,x)‖ ≤ B₀ := by
    filter_upwards [hGood, ae_restrict_mem (measurableSet_Ioo)] with t ht htI
    intro x hx
    rw [hslice t htI x]
    exact ht.1 x
  have hTimeFinite : μT Set.univ < (⊤ : ℝ≥0∞) := by
    dsimp [μT]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchyMollifiedEndpointsSliceJetFiniteTimeMeasure : IsFiniteMeasure μT :=
    ⟨hTimeFinite⟩
  have hMajorant : MemLp (fun _ : ℝ => B₀) 2 μT := memLp_const B₀
  have hvmem : MemLp v 2 (volume.restrict (Ioo 0 T ×ˢ K)) :=
    lionsMemLp_of_compact_timeMajorant (Ioo 0 T) K hK (fun _ => B₀) hMajorant v
      hv.aestronglyMeasurable hBbound
  refine ⟨hvmem, C, hCnonneg, ?_⟩
  filter_upwards [hGood, ae_restrict_mem (measurableSet_Ioo)] with t ht htI
  intro x hx
  have hvEq : (fun y : Phase d => v (t,y)) = phaseMollify φ δ (u t) :=
    funext (hslice t htI)
  rw [hvEq]
  exact ht.2 x

end GKEK.Internal.Cauchy

end
