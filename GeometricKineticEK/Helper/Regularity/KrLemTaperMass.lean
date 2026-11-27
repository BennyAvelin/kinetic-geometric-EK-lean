/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemTaperWholeSpace
public import Mathlib.MeasureTheory.Measure.Support

/-! # Mass of the tapered defect

The mass step in the proof of the terminal taper and whole-space defect mass. -/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Topology Laplacian

namespace GKEK.Internal.Regularity

private theorem taperMassOperatorsZeroAt {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (V : Set (ℝ × GKEK.Phase d)) (hVopen : IsOpen V)
    (hψone : ∀ z ∈ V, ψ z = 1) (z : ℝ × GKEK.Phase d) (hzV : z ∈ V) :
    GKEK.kineticTransport ψ z = 0 ∧ GKEK.lapP ψ z = 0 ∧ GKEK.gradP ψ z = 0 := by
  have hlocal : (fun w => ψ w) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [hVopen.mem_nhds hzV] with w hw
    exact hψone w hw
  have htimeMap : Filter.Tendsto (fun t : ℝ => (t, z.2)) (𝓝 z.1) (𝓝 z) := by
    exact (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have htimeLocal := hlocal.comp_tendsto htimeMap
  have htimeLocal' : (fun t : ℝ => ψ (t, z.2)) =ᶠ[𝓝 z.1] fun _ => (1 : ℝ) := by
    change (fun t : ℝ => ψ (t, z.2)) =ᶠ[𝓝 z.1] fun _ => (1 : ℝ)
    exact htimeLocal
  have hdT : GKEK.dT ψ z = 0 := by
    change deriv (fun t : ℝ => ψ (t, z.2)) z.1 = 0
    rw [htimeLocal'.deriv_eq]
    simp
  have hqMap : Continuous (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    change Continuous (fun q => WithLp.toLp 2 (q, z.2.p))
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_id.prodMk continuous_const)
  have hqSliceMap : Filter.Tendsto (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p))
      (𝓝 z.2.q) (𝓝 z) := by
    exact (continuous_const.prodMk hqMap).continuousAt.tendsto
  have hqLocal := hlocal.comp_tendsto hqSliceMap
  have hqLocal' :
      (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
        fun _ => (1 : ℝ) := by
    change (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      fun _ => (1 : ℝ)
    exact hqLocal
  have hgradQ : GKEK.gradQ ψ z = 0 := by
    change gradient (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q = 0
    rw [hqLocal'.gradient_eq]
    simp
  have hpMap : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change Continuous (fun p => WithLp.toLp 2 (z.2.q, p))
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk continuous_id)
  have hpSliceMap : Filter.Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
      (𝓝 z.2.p) (𝓝 z) := by
    exact (continuous_const.prodMk hpMap).continuousAt.tendsto
  have hpLocal := hlocal.comp_tendsto hpSliceMap
  have hpLocal' :
      (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
        fun _ => (1 : ℝ) := by
    change (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      fun _ => (1 : ℝ)
    exact hpLocal
  have hgradP : GKEK.gradP ψ z = 0 := by
    change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = 0
    rw [hpLocal'.gradient_eq]
    simp
  have hlapP : GKEK.lapP ψ z = 0 := by
    change Δ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = 0
    have hcongr := (InnerProductSpace.laplacian_congr_nhds hpLocal').eq_of_nhds
    simpa using hcongr
  refine ⟨?_, hlapP, hgradP⟩
  simp [GKEK.kineticTransport, hdT, hgradQ]

/-- The mass step in the proof of the terminal taper and whole-space defect mass: testing the
tapered equation by a compact smooth function equal to one near all data supports identifies the
defect's total mass with the tapered forcing integral and bounds it uniformly. -/
theorem taperedDefectMass {d : ℕ}
    (gσ : ℝ × GKEK.Phase d → ℝ) (F₁σ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ) (η : ℝ × GKEK.Phase d → ℝ)
    (mσ : Measure (ℝ × GKEK.Phase d))
    (hgInt : Integrable gσ) (hF₁Int : Integrable F₁σ) (hF₂Int : Integrable F₂)
    [IsFiniteMeasure mσ]
    (hgCompact : HasCompactSupport gσ) (hF₁Compact : HasCompactSupport F₁σ)
    (hF₂Compact : HasCompactSupport F₂) (hmCompact : IsCompact mσ.support)
    (hηsmooth : ContDiff ℝ ∞ η) (hηrange : ∀ z, 0 ≤ η z ∧ η z ≤ 1)
    (hEq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      ∫ z, gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume +
          ∫ z, η z * F₂ z * φ z ∂volume - ∫ z', φ z' ∂mσ)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψsmooth : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψone : ∃ V : Set (ℝ × GKEK.Phase d), IsOpen V ∧
      (Function.support gσ ∪ Function.support F₁σ ∪ Function.support F₂ ∪ mσ.support) ⊆ V ∧
      ∀ z ∈ V, ψ z = 1) :
    (mσ Set.univ).toReal = ∫ z, η z * F₂ z ∂volume ∧
      ∫ z, η z * F₂ z ∂volume ≤ ∫ z, |F₂ z| ∂volume := by
  rcases hψone with ⟨V, hVopen, hVsupport, hVone⟩
  have _inputData : Integrable gσ ∧ Integrable F₁σ ∧ HasCompactSupport gσ ∧
      HasCompactSupport F₁σ ∧ HasCompactSupport F₂ :=
    ⟨hgInt, hF₁Int, hgCompact, hF₁Compact, hF₂Compact⟩
  have _hmCompact := hmCompact
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := hψsmooth
  have hψCD : ContDiff ℝ ∞ ψ := hψtest.1
  have hψEq := hEq ψ hψtest
  have hzeroG : ∫ z, gσ z * (-GKEK.kineticTransport ψ z - GKEK.lapP ψ z) ∂volume = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    by_cases hgz : gσ z = 0
    · simp [hgz]
    · have hzsupport : z ∈ Function.support gσ := by
        simpa [Function.support] using hgz
      have hzV : z ∈ V := hVsupport (by simp [hzsupport])
      have hzero := taperMassOperatorsZeroAt ψ V hVopen hVone z hzV
      simp [hzero.1, hzero.2.1]
  have hzeroF₁ : ∫ z, inner ℝ (F₁σ z) (GKEK.gradP ψ z) ∂volume = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    by_cases hF₁z : F₁σ z = 0
    · simp [hF₁z]
    · have hzsupport : z ∈ Function.support F₁σ := by
        simpa [Function.support] using hF₁z
      have hzV : z ∈ V := hVsupport (by simp [hzsupport])
      have hzero := taperMassOperatorsZeroAt ψ V hVopen hVone z hzV
      simp [hzero.2.2]
  have hηF₂Int : Integrable (fun z => η z * F₂ z) volume := by
    have hηmeas : AEStronglyMeasurable η volume := hηsmooth.continuous.aestronglyMeasurable
    have hηbound : ∀ᵐ z ∂volume, ‖η z‖ ≤ 1 := by
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (hηrange z).1]
      exact hηrange z |>.2
    simpa only [mul_comm] using hF₂Int.mul_bdd hηmeas hηbound
  have hsourceAE : (fun z => η z * F₂ z * ψ z) =ᵐ[volume]
      fun z => η z * F₂ z := by
    filter_upwards with z
    by_cases hF₂z : F₂ z = 0
    · simp [hF₂z]
    · have hzsupport : z ∈ Function.support F₂ := by
        simpa [Function.support] using hF₂z
      have hzV : z ∈ V := hVsupport (by simp [hzsupport])
      rw [hVone z hzV]
      ring
  have hsource : ∫ z, η z * F₂ z * ψ z ∂volume = ∫ z, η z * F₂ z ∂volume :=
    integral_congr_ae hsourceAE
  have hmeasureAE : (fun z => ψ z) =ᵐ[mσ] fun _ => (1 : ℝ) := by
    filter_upwards [Measure.support_mem_ae (μ := mσ)] with z hz
    have hzV : z ∈ V := hVsupport (by simp [hz])
    exact hVone z hzV
  have hmeasureIntegral : ∫ z, ψ z ∂mσ = (mσ Set.univ).toReal := by
    calc
      ∫ z, ψ z ∂mσ = ∫ z, (1 : ℝ) ∂mσ := integral_congr_ae hmeasureAE
      _ = (mσ Set.univ).toReal := by simp [Measure.real]
  have hmassIntegral : ∫ z, ψ z ∂mσ = ∫ z, η z * F₂ z ∂volume := by
    rw [hzeroG, hzeroF₁, hsource] at hψEq
    linarith
  have hηF₂Bound : ∀ z, η z * F₂ z ≤ |F₂ z| := by
    intro z
    have hηabs : |η z| ≤ 1 := by
      rw [abs_of_nonneg (hηrange z).1]
      exact hηrange z |>.2
    calc
      η z * F₂ z ≤ |η z * F₂ z| := le_abs_self _
      _ = |η z| * |F₂ z| := abs_mul _ _
      _ ≤ |F₂ z| := by
        calc
          |η z| * |F₂ z| ≤ 1 * |F₂ z| :=
            mul_le_mul_of_nonneg_right hηabs (abs_nonneg _)
          _ = |F₂ z| := one_mul _
  refine ⟨?_, integral_mono_ae hηF₂Int hF₂Int.abs
    (Filter.Eventually.of_forall hηF₂Bound)⟩
  calc
    (mσ Set.univ).toReal = ∫ z, ψ z ∂mσ := hmeasureIntegral.symm
    _ = ∫ z, η z * F₂ z ∂volume := hmassIntegral

end GKEK.Internal.Regularity

end
