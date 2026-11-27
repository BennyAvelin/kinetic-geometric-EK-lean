/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import TauCeti.Analysis.Distribution.OrderZero
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
public import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Radon representation of positive distributions
-/

@[expose] public noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped Distributions CompactlySupported BoundedContinuousFunction

namespace GKEK.Internal.Std

private theorem positiveDistribution_orderZeroBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (T : Distribution Ω ℝ (⊤ : ℕ∞))
    (hT : ∀ φ : TestFunction Ω ℝ (⊤ : ℕ∞), (∀ x : E, 0 ≤ φ x) → 0 ≤ T φ) :
    ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∃ C, ∀ φ : TestFunction Ω ℝ (⊤ : ℕ∞), tsupport φ ⊆ K →
        |T φ| ≤ C * ‖(φ : E →ᵇ ℝ)‖ := by
  intro K hK hKΩ
  obtain ⟨χ, hχ1, hχ01⟩ :=
    TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) hK hKΩ
  refine ⟨T χ, ?_⟩
  intro φ hφ
  let M : ℝ := ‖(φ : E →ᵇ ℝ)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hχK (x : E) (hx : x ∈ K) : χ x = 1 := hχ1.self_of_nhdsSet x hx
  have hφbound (x : E) : |φ x| ≤ M := by
    have h := (φ : E →ᵇ ℝ).norm_coe_le_norm x
    simpa [M, Real.norm_eq_abs] using h
  have hzero (x : E) (hx : x ∉ K) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (hφ hs))
  let φplus : TestFunction Ω ℝ (⊤ : ℕ∞) := M • χ + φ
  let φminus : TestFunction Ω ℝ (⊤ : ℕ∞) := M • χ - φ
  have hplus : ∀ x : E, 0 ≤ φplus x := by
    intro x
    by_cases hx : x ∈ K
    · rw [show φplus x = M * χ x + φ x by simp [φplus]]
      rw [hχK x hx]
      have hxlo : -M ≤ φ x := (abs_le.mp (hφbound x)).1
      linarith
    · rw [show φplus x = M * χ x + φ x by simp [φplus], hzero x hx]
      exact add_nonneg (mul_nonneg hM (hχ01 x).1) (by simp)
  have hminus : ∀ x : E, 0 ≤ φminus x := by
    intro x
    by_cases hx : x ∈ K
    · rw [show φminus x = M * χ x - φ x by simp [φminus]]
      rw [hχK x hx]
      have hxhi : φ x ≤ M := (abs_le.mp (hφbound x)).2
      linarith
    · rw [show φminus x = M * χ x - φ x by simp [φminus], hzero x hx]
      simpa using mul_nonneg hM (hχ01 x).1
  have hp := hT φplus hplus
  have hm := hT φminus hminus
  simp only [φplus, map_add, map_smul, smul_eq_mul] at hp
  simp only [φminus, map_sub, map_smul, smul_eq_mul] at hm
  have habs : |T φ| ≤ M * T χ := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa [M, mul_comm] using habs

set_option linter.style.haveILetI false in
private theorem positiveDistribution_measurePair_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω : Opens E)
    (T : Distribution Ω ℝ (⊤ : ℕ∞))
    (hT : ∀ φ : TestFunction Ω ℝ (⊤ : ℕ∞), (∀ x : E, 0 ≤ φ x) → 0 ≤ T φ)
    (ν₁ ν₂ : Measure Ω) (hν₁ : ν₁.Regular) (hν₂ : ν₂.Regular)
    (hrep : ∀ φ : TestFunction Ω ℝ (⊤ : ℕ∞),
      T φ = ∫ x : Ω, φ (x : E) ∂ν₁ - ∫ x : Ω, φ (x : E) ∂ν₂) :
    ν₂ ≤ ν₁ := by
  letI instStdPositiveDistributionRadonNu1Regular : ν₁.Regular := hν₁
  letI instStdPositiveDistributionRadonNu2Regular : ν₂.Regular := hν₂
  have hcompact : ∀ K : Set Ω, IsCompact K → ν₂ K ≤ ν₁ K := by
    intro K hK
    by_contra hnot
    have hlt : ν₁ K < ν₂ K := lt_of_not_ge hnot
    obtain ⟨V, hKV, hVopen, hVlt⟩ :=
      MeasureTheory.Measure.OuterRegular.outerRegular (μ := ν₁) hK.measurableSet (ν₂ K) hlt
    obtain ⟨W₀, hW₀, hpre₀⟩ :=
      (isOpen_induced_iff (f := (Subtype.val : Ω → E))).mp hVopen
    let W : Set E := W₀ ∩ (Ω : Set E)
    have hW : IsOpen W := hW₀.inter Ω.isOpen
    have hWΩ : W ⊆ (Ω : Set E) := inter_subset_right
    have hpre : Subtype.val ⁻¹' W = V := by
      ext x
      simp [W, ← hpre₀]
    let Kₑ : Set E := Subtype.val '' K
    have hKₑ : IsCompact Kₑ := hK.image continuous_subtype_val
    have hKₑW : Kₑ ⊆ W := by
      rintro x ⟨y, hy, rfl⟩
      have hyV : y ∈ V := hKV hy
      have hyW₀ : (y : E) ∈ W₀ := by
        have : y ∈ Subtype.val ⁻¹' W₀ := by rw [hpre₀]; exact hyV
        exact this
      exact ⟨hyW₀, y.2⟩
    obtain ⟨χ, hχ01, hχ1, hχW⟩ :=
      TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞))
        hKₑ hW hKₑW hWΩ
    let S : Set Ω := Subtype.val ⁻¹' tsupport χ
    have hScompact : IsCompact S := by
      dsimp [S]
      exact Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
        χ.hasCompactSupport.isCompact (by simpa using hχW.trans hWΩ)
    have hSV : S ⊆ V := by
      intro x hx
      have hxW : (x : E) ∈ W := hχW hx
      have hxW₀ : (x : E) ∈ W₀ := hxW.1
      have : x ∈ Subtype.val ⁻¹' W₀ := hxW₀
      rwa [hpre₀] at this
    let eK : Ω → ℝ := K.indicator (fun _ => (1 : ℝ))
    let eS : Ω → ℝ := S.indicator (fun _ => (1 : ℝ))
    have hχonK (x : Ω) (hx : x ∈ K) : χ (x : E) = 1 := by
      have hxₑ : (x : E) ∈ Kₑ := ⟨x, hx, rfl⟩
      exact hχ1.self_of_nhdsSet (x : E) hxₑ
    have heKχ (x : Ω) : eK x ≤ χ (x : E) := by
      by_cases hx : x ∈ K
      · simp [eK, hx, hχonK x hx]
      · simpa [eK, hx] using (hχ01 (x : E)).1
    have hχeS (x : Ω) : χ (x : E) ≤ eS x := by
      by_cases hx : x ∈ S
      · simpa [eS, hx] using (hχ01 (x : E)).2
      · have hz : χ (x : E) = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [eS, hx, hz]
    have hIntK₁ : Integrable eK ν₁ := by
      rw [integrable_indicator_iff hK.measurableSet]
      exact integrableOn_const hK.measure_ne_top
    have hIntK₂ : Integrable eK ν₂ := by
      rw [integrable_indicator_iff hK.measurableSet]
      exact integrableOn_const hK.measure_ne_top
    have hIntS₁ : Integrable eS ν₁ := by
      rw [integrable_indicator_iff hScompact.measurableSet]
      exact integrableOn_const hScompact.measure_ne_top
    have hχmap : ⇑χ.toCompactlySupportedContinuousMap = fun x : Ω => χ (x : E) :=
      funext (TestFunction.toCompactlySupportedContinuousMap_apply χ)
    have hχInt₁ : Integrable (fun x : Ω => χ (x : E)) ν₁ := by
      rw [← hχmap]
      exact χ.toCompactlySupportedContinuousMap.integrable
    have hχInt₂ : Integrable (fun x : Ω => χ (x : E)) ν₂ := by
      rw [← hχmap]
      exact χ.toCompactlySupportedContinuousMap.integrable
    have hlow : ν₂.real K ≤ ∫ x : Ω, χ (x : E) ∂ν₂ := by
      calc
        ν₂.real K = ∫ x : Ω, eK x ∂ν₂ := by simp [eK, hK.measurableSet]
        _ ≤ ∫ x : Ω, χ (x : E) ∂ν₂ :=
          integral_mono hIntK₂ hχInt₂ heKχ
    have hhigh : ∫ x : Ω, χ (x : E) ∂ν₁ ≤ ν₁.real V := by
      calc
        ∫ x : Ω, χ (x : E) ∂ν₁ ≤ ∫ x : Ω, eS x ∂ν₁ :=
          integral_mono hχInt₁ hIntS₁ hχeS
        _ = ν₁.real S := by simp [eS, hScompact.measurableSet]
        _ ≤ ν₁.real V := by
          rw [Measure.real_def, Measure.real_def]
          have hSfinite : ν₁ S ≠ ⊤ := hScompact.measure_ne_top
          have hVfinite : ν₁ V ≠ ⊤ := ne_of_lt (hVlt.trans hK.measure_lt_top)
          exact (ENNReal.toReal_le_toReal hSfinite hVfinite).2 (measure_mono hSV)
    have hpairpos : ∫ x : Ω, χ (x : E) ∂ν₂ ≤ ∫ x : Ω, χ (x : E) ∂ν₁ := by
      have hp := hT χ (fun x => (hχ01 x).1)
      rw [hrep χ] at hp
      linarith
    have hK₂finite : ν₂ K ≠ ⊤ := hK.measure_ne_top
    have hVfinite : ν₁ V ≠ ⊤ := ne_of_lt (hVlt.trans hK.measure_lt_top)
    have hVltReal : ν₁.real V < ν₂.real K := by
      rw [Measure.real_def, Measure.real_def]
      exact (ENNReal.toReal_lt_toReal hVfinite hK₂finite).2 hVlt
    exact (not_lt_of_ge (hlow.trans (hpairpos.trans hhigh))) hVltReal
  apply Measure.le_iff.2
  intro A hA
  by_contra hnot
  have hlt : ν₁ A < ν₂ A := lt_of_not_ge hnot
  obtain ⟨V, hAV, hVopen, hVlt⟩ :=
    MeasureTheory.Measure.OuterRegular.outerRegular (μ := ν₁) hA (ν₂ A) hlt
  have hopen : ν₂ V ≤ ν₁ V := by
    rw [hVopen.measure_eq_iSup_isCompact ν₂, hVopen.measure_eq_iSup_isCompact ν₁]
    refine iSup_le fun K => ?_
    refine iSup_le fun hKV' => ?_
    exact iSup_le fun hK' =>
      le_iSup_of_le K (le_iSup_of_le hKV' (le_iSup_of_le hK' (hcompact K hK')))
  exact (not_lt_of_ge (le_trans (measure_mono hAV) hopen)) hVlt

set_option linter.style.haveILetI false in

/-- **The representation of positive distributions by Radon measures.** Every positive real
distribution on an open subset of a finite-dimensional real normed space is integration against a
regular measure finite on compact sets. -/
theorem positiveDistributionRadon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) (T : Distribution Ω ℝ (⊤ : ℕ∞))
    (hT : ∀ φ : TestFunction Ω ℝ (⊤ : ℕ∞), (∀ x : E, 0 ≤ φ x) → 0 ≤ T φ) :
    ∃ μ : Measure Ω, μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧
      ∀ φ : TestFunction Ω ℝ (⊤ : ℕ∞),
        T φ = (∫ x : Ω, φ (x : E) ∂μ) := by
  have hBound := positiveDistribution_orderZeroBound T hT
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hrep⟩ :=
    (Distribution.forall_exists_abs_le_iff_exists_regular T).1 hBound
  have hν₂leν₁ := positiveDistribution_measurePair_le Ω T hT ν₁ ν₂ hν₁ hν₂ hrep
  letI instStdPositiveDistributionRadonNu1Regular : ν₁.Regular := hν₁
  letI instStdPositiveDistributionRadonNu2Regular : ν₂.Regular := hν₂
  letI instStdPositiveDistributionRadonOmegaLocallyCompact : LocallyCompactSpace Ω :=
    Ω.isOpen.locallyCompactSpace
  let Λ : C_c(Ω, ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f : C_c(Ω, ℝ) => (∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂)
    map_add' := fun f g => by
      change (∫ x, f x + g x ∂ν₁) - (∫ x, f x + g x ∂ν₂) = _
      rw [integral_add f.integrable g.integrable, integral_add f.integrable g.integrable]
      ring
    map_smul' := fun c f => by
      change (∫ x, c * f x ∂ν₁) - (∫ x, c * f x ∂ν₂) =
        c * ((∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂))
      rw [integral_const_mul c, integral_const_mul c]
      ring
  }
  have hΛtest (φ : TestFunction Ω ℝ (⊤ : ℕ∞)) :
      Λ φ.toCompactlySupportedContinuousMap = T φ := by
    simpa [Λ, TestFunction.toCompactlySupportedContinuousMap_apply] using (hrep φ).symm
  have hΛpos : ∀ f : C_c(Ω, ℝ), 0 ≤ f → 0 ≤ Λ f := by
    intro f hf
    have hmono := MeasureTheory.integral_mono_measure hν₂leν₁
      (ae_of_all _ hf) (f.integrable (μ := ν₁))
    change 0 ≤ (∫ x, f x ∂ν₁) - ∫ x, f x ∂ν₂
    linarith
  let PΛ : C_c(Ω, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ hΛpos
  let μ : Measure Ω := RealRMK.rieszMeasure PΛ
  have hμreg : μ.Regular := by
    dsimp [μ]
    exact RealRMK.regular_rieszMeasure PΛ
  refine ⟨μ, hμreg, hμreg.toIsFiniteMeasureOnCompacts, ?_⟩
  intro φ
  calc
    T φ = Λ φ.toCompactlySupportedContinuousMap := (hΛtest φ).symm
    _ = PΛ φ.toCompactlySupportedContinuousMap := rfl
    _ = ∫ x : Ω, φ (x : E) ∂μ := by
      symm
      simpa [μ] using
        (RealRMK.integral_rieszMeasure PΛ φ.toCompactlySupportedContinuousMap)

end GKEK.Internal.Std

end
