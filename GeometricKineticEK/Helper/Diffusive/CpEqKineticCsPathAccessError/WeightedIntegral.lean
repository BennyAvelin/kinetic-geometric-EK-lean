/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Weighted integral bound for the path-access error

A step in the proof of equation (cp:eq:kinetic-cs-path-access-error). The nested integral of
`χ |ψ| w f` over `I × T` is bounded by `M B √|I × Y| ‖W‖₂`, with `W = f` where `ψ ≠ 0` and `W = 0`
elsewhere. -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Diffusive

section WeightedIntegral

variable {m : ℕ}

/-- Pointwise bounds `0 ≤ F ≤ M B W` for the weighted integrand on `I × T`. -/
private theorem kineticCsPathAccessWeightedIntegral_pointwise
    {I : Set ℝ} {T : Set (EuclideanSpace ℝ (Fin m))}
    {ψ : ℝ → ℝ} {χ : EuclideanSpace ℝ (Fin m) → ℝ}
    {w f : ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hχrange : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hf0 : ∀ p, 0 ≤ f p) {M B : ℝ}
    (hM : 0 ≤ M) (hderiv : ∀ s ∈ I, |ψ s| ≤ M)
    (hwBound : ∀ s ∈ I, ∀ y ∈ T, ψ s ≠ 0 → w (s, y) ∈ Icc (0 : ℝ) B)
    (p : ℝ × EuclideanSpace ℝ (Fin m)) (hp : p ∈ I ×ˢ T) :
    0 ≤ χ p.2 * |ψ p.1| * w p * f p ∧
      χ p.2 * |ψ p.1| * w p * f p ≤
        M * B * (if ψ p.1 ≠ 0 then f p else 0) := by
  obtain ⟨hs, hy⟩ := hp
  by_cases hψ : ψ p.1 ≠ 0
  · obtain ⟨hw0, hwB⟩ := hwBound p.1 hs p.2 hy hψ
    obtain ⟨hχ0, hχ1⟩ := hχrange p.2
    have hψM := hderiv p.1 hs
    have hf := hf0 p
    simp only [hψ, ne_eq, not_false_eq_true, ite_true]
    refine ⟨by positivity, ?_⟩
    have h1 : χ p.2 * |ψ p.1| ≤ 1 * M := mul_le_mul hχ1 hψM (abs_nonneg _) zero_le_one
    have h2 : χ p.2 * |ψ p.1| * w p ≤ 1 * M * B :=
      mul_le_mul h1 hwB hw0 (by positivity)
    calc χ p.2 * |ψ p.1| * w p * f p ≤ 1 * M * B * f p :=
          mul_le_mul_of_nonneg_right h2 hf
      _ = M * B * f p := by ring
  · have h0 : ψ p.1 = 0 := not_not.mp hψ
    simp [h0]

/-- Hölder's inequality against the constant `1` on a finite measure space. -/
private theorem kineticCsPathAccessWeightedIntegral_holder
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {W : α → ℝ} (hW0 : ∀ p, 0 ≤ W p) (hW : MemLp W 2 μ) :
    ∫ p, W p ∂μ ≤ Real.sqrt (μ.real univ) * Real.sqrt (∫ p, W p ^ 2 ∂μ) := by
  have hOneMem : MemLp (fun _ : α => (1 : ℝ)) 2 μ := memLp_const 1
  have h22 : (2 : ℝ).HolderConjugate (2 : ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ)) h22
    (ae_of_all _ fun _ => (show 0 ≤ (1 : ℝ) by norm_num))
    (ae_of_all _ hW0) (by simpa using hOneMem) (by simpa using hW)
  have hconst : ∫ _p, (1 : ℝ) ^ (2 : ℝ) ∂μ = μ.real univ := by
    simp
  have hHolder' : ∫ p, W p ∂μ ≤
      (μ.real univ) ^ (1 / (2 : ℝ)) * (∫ p, W p ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    simpa only [hconst, one_mul] using hHolder
  have hWpow : (fun p => W p ^ (2 : ℝ)) = fun p => W p ^ 2 := by
    funext p
    exact Real.rpow_natCast (W p) 2
  simpa only [hWpow, Real.sqrt_eq_rpow] using hHolder'

/-- A step in the proof of equation (cp:eq:kinetic-cs-path-access-error): the weighted nested
integral over `I × T ⊆ I × Y` is bounded by `M B √|I × Y|` times the `L²` norm of `f` restricted to
`{ψ ≠ 0}`. -/
theorem kineticCsPathAccessWeightedIntegral
    {m : ℕ} (I : Set ℝ) (Y T : Set (EuclideanSpace ℝ (Fin m)))
    (hI : MeasurableSet I) (hT : MeasurableSet T) (hsub : T ⊆ Y)
    (hvol : volume (I ×ˢ Y) < ⊤)
    (ψ : ℝ → ℝ) (χ : EuclideanSpace ℝ (Fin m) → ℝ)
    (w f : ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (hψ : Measurable ψ) (hχ : Measurable χ) (hw : Measurable w) (hf : Measurable f)
    (hχrange : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hf0 : ∀ p, 0 ≤ f p)
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hderiv : ∀ s ∈ I, |ψ s| ≤ M)
    (hwBound : ∀ s ∈ I, ∀ y ∈ T, ψ s ≠ 0 → w (s, y) ∈ Icc (0 : ℝ) B)
    (hL2 : MemLp
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) => if ψ p.1 ≠ 0 then f p else 0) 2
      (volume.restrict (I ×ˢ T))) :
    (∫ s in I, ∫ y in T, χ y * |ψ s| * w (s, y) * f (s, y)) ≤
      M * B * Real.sqrt ((volume (I ×ˢ Y)).toReal) *
        Real.sqrt (∫ p in I ×ˢ T, (if ψ p.1 ≠ 0 then f p else 0) ^ 2) := by
  classical
  set S : Set (ℝ × EuclideanSpace ℝ (Fin m)) := I ×ˢ T with hS
  set μS : Measure (ℝ × EuclideanSpace ℝ (Fin m)) := volume.restrict S with hμS
  set W : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p => if ψ p.1 ≠ 0 then f p else 0
    with hWdef
  set F : ℝ × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p => χ p.2 * |ψ p.1| * w p * f p with hFdef
  have hSmeas : MeasurableSet S := hI.prod hT
  have hSY : S ⊆ I ×ˢ Y := prod_mono subset_rfl hsub
  have hSfin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hSY) hvol
  have : IsFiniteMeasure μS := ⟨by simpa [hμS, Measure.restrict_apply_univ] using hSfin⟩
  have hW0 : ∀ p, 0 ≤ W p := fun p => by
    by_cases h : ψ p.1 = 0 <;> simp [hWdef, h, hf0 p]
  have hWmeas : Measurable W :=
    Measurable.ite
      (measurableSet_preimage (hψ.comp measurable_fst) (measurableSet_singleton 0)).compl
      hf measurable_const
  have hFmeas : Measurable F :=
    ((((hχ.comp measurable_snd).mul (hψ.comp measurable_fst).abs).mul hw).mul hf)
  have hFbounds : ∀ p ∈ S, 0 ≤ F p ∧ F p ≤ M * B * W p := fun p hp =>
    kineticCsPathAccessWeightedIntegral_pointwise hχrange hf0 hM hderiv hwBound p hp
  have hWint : Integrable W μS := hL2.integrable (by norm_num)
  have hFint : Integrable F μS := by
    refine Integrable.mono' (hWint.const_mul (M * B)) hFmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSmeas] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hFbounds p hp).1]
    exact (hFbounds p hp).2
  have hNested : ∫ s in I, ∫ y in T, χ y * |ψ s| * w (s, y) * f (s, y) =
      ∫ p, F p ∂μS := by
    have hFprod : IntegrableOn F S (volume.prod volume) := by
      change Integrable F ((volume.prod volume).restrict S)
      simpa [hμS, Measure.volume_eq_prod] using hFint
    have hFubini := (setIntegral_prod F hFprod).symm
    calc _ = ∫ p in S, F p ∂(volume.prod volume) := hFubini
      _ = ∫ p, F p ∂μS := by simp [hμS, Measure.volume_eq_prod]
  have hFW : ∫ p, F p ∂μS ≤ M * B * ∫ p, W p ∂μS := by
    rw [← integral_const_mul]
    exact integral_mono_ae hFint (hWint.const_mul _)
      ((ae_restrict_mem hSmeas).mono fun p hp => (hFbounds p hp).2)
  have hHolder := kineticCsPathAccessWeightedIntegral_holder μS hW0 hL2
  have hMeasReal : μS.real univ = (volume S).toReal := by
    simp [hμS, Measure.real_def]
  have hVolRoot : Real.sqrt (volume S).toReal ≤ Real.sqrt (volume (I ×ˢ Y)).toReal :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono hvol.ne (measure_mono hSY))
  have hMB : 0 ≤ M * B := mul_nonneg hM hB
  have hsq : ∫ p in S, W p ^ 2 = ∫ p, W p ^ 2 ∂μS := rfl
  rw [hNested]
  calc ∫ p, F p ∂μS ≤ M * B * ∫ p, W p ∂μS := hFW
    _ ≤ M * B * (Real.sqrt (volume S).toReal * Real.sqrt (∫ p, W p ^ 2 ∂μS)) := by
      apply mul_le_mul_of_nonneg_left _ hMB
      simpa [hMeasReal] using hHolder
    _ ≤ M * B * (Real.sqrt (volume (I ×ˢ Y)).toReal * Real.sqrt (∫ p, W p ^ 2 ∂μS)) := by
      apply mul_le_mul_of_nonneg_left _ hMB
      exact mul_le_mul_of_nonneg_right hVolRoot (Real.sqrt_nonneg _)
    _ = M * B * Real.sqrt (volume (I ×ˢ Y)).toReal * Real.sqrt (∫ p, W p ^ 2 ∂μS) := by ring

end WeightedIntegral

end GKEK.Internal.Diffusive
