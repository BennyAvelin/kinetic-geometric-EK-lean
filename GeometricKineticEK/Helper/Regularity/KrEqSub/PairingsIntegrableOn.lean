/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-! # Integrability of the subsolution flux pairings -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private theorem subsolutionPairings_opNorm_bound {d : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (T : GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (hsym : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hquad : ∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ (T x) x ∧
      inner ℝ (T x) x ≤ Λ * ‖x‖ ^ 2) : ‖T‖ ≤ Λ := by
  have hSym : (T : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d).IsSymmetric := hsym
  rw [T.norm_eq_iSup_rayleighQuotient hSym]
  change (⨆ x : GKEK.Pos d, |T.rayleighQuotient x|) ≤ Λ
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hΛ
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hq : T.rayleighQuotient x = inner ℝ (T x) x / ‖x‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [hq]
  apply abs_le.mpr
  constructor
  · have hnonneg : 0 ≤ inner ℝ (T x) x / ‖x‖ ^ 2 :=
      div_nonneg (by nlinarith [(hquad x).1]) (le_of_lt hxnorm)
    nlinarith [hnonneg]
  · exact (div_le_iff₀ hxnorm).2 (hquad x).2

private theorem subsolutionPairings_inner_memLp_two_top
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α}
    (f g : α → E) (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g ⊤ μ) :
    MemLp (fun x => inner ℝ (f x) (g x)) 2 μ := by
  apply MemLp.of_bilin (inner ℝ) 1 hf hg continuous_inner
  filter_upwards with x
  simpa using nnNorm_inner_le_nnNorm (f x) (g x)

set_option linter.style.haveILetI false in
/-- A step in the proof of the distributional subsolution inequality, helper for the flux
formulation in the distributional subsolution inequality. The two flux terms are integrable because
their test factors are bounded and supported on the compact test support. -/
theorem subsolutionPairingsIntegrableOn {d : ℕ}
    (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict (tsupport φ))) :
    Integrable (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) volume ∧
      Integrable (fun z => (inner ℝ (B z) (G z) + S z) * φ z) volume := by
  rcases hcoef with ⟨hlam, hlamΛ, hAmeas, hBmeas, _hSmeas, hcoeffAE, hSbound⟩
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  let μK : Measure (ℝ × GKEK.Phase d) := volume.restrict K
  have hK : IsCompact K := by simpa [K, HasCompactSupport] using hφ.2
  have hGmem : MemLp G (2 : ℝ≥0∞) μK := hG
  have hcoeffA : ∀ᵐ z ∂volume, ‖A z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact subsolutionPairings_opNorm_bound hlam
      (le_of_lt (lt_of_lt_of_le hlam hlamΛ)) (A z) hz.1 hz.2.1
  have hcoeffB : ∀ᵐ z ∂volume, ‖B z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact hz.2.2
  have hcoeffAK : ∀ᵐ z ∂μK, ‖A z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hcoeffA.mono fun z hz _ => hz)
  have hcoeffBK : ∀ᵐ z ∂μK, ‖B z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hcoeffB.mono fun z hz _ => hz)
  have hAMem : MemLp A ⊤ μK :=
    memLp_top_of_bound hAmeas.aestronglyMeasurable Λ hcoeffAK
  have hBMem : MemLp B ⊤ μK :=
    memLp_top_of_bound hBmeas.aestronglyMeasurable Λ hcoeffBK
  have hAGmeas : AEStronglyMeasurable (fun z => A z (G z)) μK := by
    exact (ContinuousLinearMap.apply ℝ (GKEK.Pos d)).flip.aestronglyMeasurable_comp₂
      hAMem.aestronglyMeasurable hGmem.aestronglyMeasurable
  have hAGnorm : MemLp (fun z => ‖A z‖ * ‖G z‖) (2 : ℝ≥0∞) μK :=
    hAMem.norm.mul hGmem.norm
  have hAGMem : MemLp (fun z => A z (G z)) (2 : ℝ≥0∞) μK := by
    apply hAGnorm.of_le hAGmeas
    filter_upwards with z
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      ContinuousLinearMap.le_opNorm (A z) (G z)
  rcases GKEK.Internal.Wells.thermal_test_derivatives φ hφ.1 with
    ⟨_, _, hgradP, _⟩
  have hGradPcontinuous : Continuous (GKEK.gradP φ) := hgradP.1.continuous
  obtain ⟨Cgrad, hCgrad⟩ := hK.exists_bound_of_continuousOn
    hGradPcontinuous.continuousOn
  have hGradPmeas : AEStronglyMeasurable (GKEK.gradP φ) μK :=
    hGradPcontinuous.continuousOn.aestronglyMeasurable hK.measurableSet
  have hGradPAE : ∀ᵐ z ∂μK, ‖GKEK.gradP φ z‖ ≤ Cgrad := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hCgrad z hz
  have hGradPMem : MemLp (GKEK.gradP φ) ⊤ μK :=
    memLp_top_of_bound hGradPmeas Cgrad hGradPAE
  have hDiff2 : MemLp
      (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) (2 : ℝ≥0∞) μK :=
    subsolutionPairings_inner_memLp_two_top _ _ hAGMem hGradPMem
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI krEqSubPairingsIntegrableOnFiniteMeasure : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hKfinite
  have hDiff1 : MemLp
      (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) 1 μK :=
    hDiff2.mono_exponent (by norm_num)
  have hDiffOnK : IntegrableOn
      (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) K volume := by
    apply memLp_one_iff_integrable.mp hDiff1
  have hGradPzero : ∀ z, z ∉ K → GKEK.gradP φ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzGrad
    exact hz (hgradP.2 hzGrad)
  have hDiffInt : Integrable
      (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) volume :=
    hDiffOnK.integrable_of_forall_notMem_eq_zero fun z hz => by
      simp [hGradPzero z hz]
  have hSvol : MemLp S ⊤ volume := by
    change MemLp S ⊤ (volume.restrict Set.univ) at hSbound
    simpa using hSbound
  have hSK : MemLp S ⊤ μK := hSvol.mono_measure Measure.restrict_le_self
  have hBG2 : MemLp (fun z => inner ℝ (B z) (G z)) (2 : ℝ≥0∞) μK := by
    simpa only [real_inner_comm] using
      subsolutionPairings_inner_memLp_two_top G B hGmem hBMem
  have hS2 : MemLp S (2 : ℝ≥0∞) μK := hSK.mono_exponent (by norm_num)
  have hSource2 : MemLp
      (fun z => inner ℝ (B z) (G z) + S z) (2 : ℝ≥0∞) μK := hBG2.add hS2
  have hφcontinuous : Continuous φ := hφ.1.continuous
  obtain ⟨Cφ, hCφ⟩ := hK.exists_bound_of_continuousOn hφcontinuous.continuousOn
  have hφmeas : AEStronglyMeasurable φ μK :=
    hφcontinuous.continuousOn.aestronglyMeasurable hK.measurableSet
  have hφAE : ∀ᵐ z ∂μK, ‖φ z‖ ≤ Cφ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hCφ z hz
  have hφMem : MemLp φ ⊤ μK := memLp_top_of_bound hφmeas Cφ hφAE
  have hDrift2 : MemLp
      (fun z => (inner ℝ (B z) (G z) + S z) * φ z) (2 : ℝ≥0∞) μK :=
    hSource2.mul hφMem
  have hDrift1 : MemLp
      (fun z => (inner ℝ (B z) (G z) + S z) * φ z) 1 μK :=
    hDrift2.mono_exponent (by norm_num)
  have hDriftOnK : IntegrableOn
      (fun z => (inner ℝ (B z) (G z) + S z) * φ z) K volume := by
    apply memLp_one_iff_integrable.mp hDrift1
  have hφzero : ∀ z, z ∉ K → φ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (by simpa [K] using hz)
  have hDriftInt : Integrable
      (fun z => (inner ℝ (B z) (G z) + S z) * φ z) volume :=
    hDriftOnK.integrable_of_forall_notMem_eq_zero fun z hz => by
      simp [hφzero z hz]
  exact ⟨hDiffInt, hDriftInt⟩

end GKEK.Internal.Regularity

end
