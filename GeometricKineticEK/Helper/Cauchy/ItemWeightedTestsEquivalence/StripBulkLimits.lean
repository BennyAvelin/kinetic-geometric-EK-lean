/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.StripLocalIntegrability

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bulk pairing limits on a finite time strip
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem weightedTestsEquivalenceStripBulkRestrictSupport
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (A K : Set α)
    (hK : MeasurableSet K) (f : α → ℝ) (hf : ∀ x, x ∉ K → f x = 0) :
    ∫ x in A, f x ∂μ = ∫ x, f x ∂μ.restrict (K ∩ A) := by
  have hfindicator : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hf x hx]
  calc
    ∫ x in A, f x ∂μ = ∫ x, f x ∂μ.restrict A := rfl
    _ = ∫ x, K.indicator f x ∂μ.restrict A := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (congrFun hfindicator x).symm
    _ = ∫ x in K, f x ∂μ.restrict A := integral_indicator hK
    _ = ∫ x, f x ∂(μ.restrict A).restrict K := rfl
    _ = ∫ x, f x ∂μ.restrict (K ∩ A) := by
      rw [Measure.restrict_restrict hK]

/-- A step in the proof of item (item:weighted-tests-equivalence): uniformly convergent, compactly
supported test sequences have convergent bulk pairings on the open finite strip. -/
theorem weightedTestsEquivalenceStripBulkTestLimits {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (a : ℝ × Phase d → ℝ)
    (ha : LocallyIntegrableOn a (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod (gibbs U ε)))
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (vPlus vMinus : ℕ → ℝ × Phase d → ℝ)
    (hc : ∀ j, Continuous (vPlus j) ∧ Continuous (vMinus j))
    (hs : ∀ j, tsupport (vPlus j) ⊆ tsupport ψ ∧ tsupport (vMinus j) ⊆ tsupport ψ)
    (hp : TendstoUniformly vPlus (fun z => ψ z / gibbsDensity U ε z.2) atTop)
    (hm : TendstoUniformly vMinus (fun z => ψ z * gibbsDensity U ε z.2) atTop) :
    let A := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
    Tendsto (fun j => ∫ z in A, a z * vPlus j z ∂(volume.prod (gibbs U ε))) atTop
      (𝓝 (∫ z in A, a z * ψ z ∂(volume.prod volume))) ∧
    Tendsto (fun j => ∫ z in A, a z * vMinus j z ∂(volume.prod volume)) atTop
      (𝓝 (∫ z in A, a z * ψ z ∂(volume.prod (gibbs U ε)))) := by
  classical
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let K : Set (ℝ × Phase d) := tsupport ψ
  let C : Set (ℝ × Phase d) := K ∩ A
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μV : Measure (ℝ × Phase d) := volume.prod volume
  let r : ℝ × Phase d → ℝ := fun z => gibbsDensity U ε z.2
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (r z)
  let Fplus : ℕ → ℝ × Phase d → ℝ := fun j z => a z * (r z * vPlus j z)
  let Gplus : ℝ × Phase d → ℝ := fun z => a z * ψ z
  let Fminus : ℕ → ℝ × Phase d → ℝ := fun j z => a z * vMinus j z
  let Gminus : ℝ × Phase d → ℝ := fun z => a z * (ψ z * r z)
  -- The common compact support localizes all four pairings.
  have hK : IsCompact K := hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hAmeas : MeasurableSet A := measurableSet_Ioo.prod (by simp)
  have hCmeas : MeasurableSet C := hKmeas.inter hAmeas
  have hψcont : Continuous ψ := hψ.1.continuous
  have hψzero (z : ℝ × Phase d) (hz : z ∉ K) : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
  have hvPlusZero (j : ℕ) (z : ℝ × Phase d) (hz : z ∉ K) : vPlus j z = 0 := by
    by_contra hne
    exact hz ((hs j).1 (subset_tsupport (vPlus j) (Function.mem_support.mpr hne)))
  have hvMinusZero (j : ℕ) (z : ℝ × Phase d) (hz : z ∉ K) : vMinus j z = 0 := by
    by_contra hne
    exact hz ((hs j).2 (subset_tsupport (vMinus j) (Function.mem_support.mpr hne)))
  have hUq : ContinuousOn U (Phase.q '' (Set.univ : Set (Phase d))) := by
    exact hLip.continuous.continuousOn.mono (Set.subset_univ _)
  have hdensity := weightedTestsEquivalenceDensityContinuousOn U ε hε Set.univ hUq
  have hrcont : Continuous r := by
    apply continuousOn_univ.mp
    exact hdensity.1.comp continuous_snd.continuousOn (by
      intro z hz
      exact Set.mem_univ _)
  have hrpos (z : ℝ × Phase d) : 0 < r z := by
    exact hdensity.2 z.2
  have hrne (z : ℝ × Phase d) : r z ≠ 0 := (hrpos z).ne'
  -- Transfer the given strip integrability to Lebesgue measure on the support.
  have hlocal := weightedTestsEquivalenceStripLocalIntegrability U ε T hε hLip a ha K hK
  have haV' : Integrable a ((μV.restrict A).restrict K) := by
    simpa [A, μV] using hlocal.2.integrable
  have haV : Integrable a (μV.restrict C) := by
    change Integrable a (μV.restrict (K ∩ A))
    rw [← Measure.restrict_restrict hKmeas]
    exact haV'
  -- The product-density identity is needed only over the compact support.
  have hKx : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hProduct := weightedTestsEquivalenceProductDensityOnCompactBase U ε hε
    (Set.univ : Set (Phase d)) hUq (Prod.snd '' K) hKx (Set.subset_univ _) volume
  have hBsubset : C ⊆ Set.univ ×ˢ (Prod.snd '' K) := by
    intro z hz
    exact ⟨Set.mem_univ _, ⟨z, hz.1, rfl⟩⟩
  have hρmeas : AEMeasurable ρ (μV.restrict C) := by
    simpa [ρ, μV] using
      hProduct.1.mono_measure (Measure.restrict_mono_set (volume.prod volume) hBsubset)
  have hρfinite : ∀ᵐ z ∂(μV.restrict C), ρ z < (⊤ : ℝ≥0∞) := by
    filter_upwards [] with z
    exact ENNReal.ofReal_lt_top
  have hmeasureB : μG.restrict (Set.univ ×ˢ (Prod.snd '' K)) =
      (μV.restrict (Set.univ ×ˢ (Prod.snd '' K))).withDensity ρ := by
    simpa [ρ, μG, μV] using hProduct.2
  have hmeasureC : μG.restrict C = (μV.restrict C).withDensity ρ := by
    calc
      μG.restrict C = (μG.restrict (Set.univ ×ˢ (Prod.snd '' K))).restrict C := by
        symm
        exact Measure.restrict_restrict_of_subset hBsubset
      _ = ((μV.restrict (Set.univ ×ˢ (Prod.snd '' K))).withDensity ρ).restrict C := by
        rw [hmeasureB]
      _ = ((μV.restrict (Set.univ ×ˢ (Prod.snd '' K))).restrict C).withDensity ρ := by
        exact MeasureTheory.restrict_withDensity' C ρ
      _ = (μV.restrict C).withDensity ρ := by
        rw [Measure.restrict_restrict_of_subset hBsubset]
  -- Compactness bounds the limiting coefficients uniformly.
  obtain ⟨Bρ, hBρ⟩ := hK.exists_bound_of_continuousOn hrcont.continuousOn
  let Cρ : ℝ := |Bρ| + 1
  have hCρ : 0 < Cρ := by positivity
  have hrbound (z : ℝ × Phase d) (hz : z ∈ K) : |r z| ≤ Cρ := by
    calc
      |r z| ≤ Bρ := hBρ z hz
      _ ≤ |Bρ| := le_abs_self Bρ
      _ ≤ Cρ := by simp [Cρ]
  obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn hψcont.continuousOn
  let Cψ : ℝ := |Bψ| + 1
  have hCψbound (z : ℝ × Phase d) (hz : z ∈ K) : |ψ z| ≤ Cψ := by
    calc
      |ψ z| ≤ Bψ := hBψ z hz
      _ ≤ |Bψ| := le_abs_self Bψ
      _ ≤ Cψ := by simp [Cψ]
  have hplusCoeffBound : ∀ᶠ j in atTop, ∀ z ∈ K,
      |r z * vPlus j z| ≤ Cψ + 1 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp hp) (1 / Cρ) (by positivity))
    filter_upwards [Filter.eventually_ge_atTop N] with j hj z hz
    have hclose := hN j hj z
    have hclose' : |vPlus j z - ψ z / r z| < 1 / Cρ := by
      simpa [Real.dist_eq, abs_sub_comm] using hclose
    have hsum : r z * vPlus j z = r z * (vPlus j z - ψ z / r z) + ψ z := by
      field_simp [hrne z]
      ring
    calc
      |r z * vPlus j z| ≤ |r z * (vPlus j z - ψ z / r z)| + |ψ z| := by
        rw [hsum]
        exact abs_add_le _ _
      _ = |r z| * |vPlus j z - ψ z / r z| + |ψ z| := by rw [abs_mul]
      _ ≤ Cρ * (1 / Cρ) + |ψ z| := by
        apply add_le_add
        · calc
            |r z| * |vPlus j z - ψ z / r z|
                ≤ Cρ * |vPlus j z - ψ z / r z| :=
                  mul_le_mul_of_nonneg_right (hrbound z hz) (abs_nonneg _)
            _ ≤ Cρ * (1 / Cρ) :=
              mul_le_mul_of_nonneg_left hclose'.le (le_of_lt hCρ)
        · exact le_rfl
      _ = 1 + |ψ z| := by field_simp [ne_of_gt hCρ]
      _ ≤ 1 + Cψ := by
        simpa [add_comm] using add_le_add_right (hCψbound z hz) 1
      _ = Cψ + 1 := by ring
  -- Bound the direct-weight family by its continuous limit on the same support.
  have hminusTargetCont : Continuous (fun z : ℝ × Phase d => ψ z * r z) := hψcont.mul hrcont
  obtain ⟨Bm, hBm⟩ := hK.exists_bound_of_continuousOn hminusTargetCont.continuousOn
  let Cm : ℝ := |Bm| + 1
  have hminusTargetBound (z : ℝ × Phase d) (hz : z ∈ K) : |ψ z * r z| ≤ Cm := by
    calc
      |ψ z * r z| ≤ Bm := hBm z hz
      _ ≤ |Bm| := le_abs_self Bm
      _ ≤ Cm := by simp [Cm]
  have hminusCoeffBound : ∀ᶠ j in atTop, ∀ z ∈ K,
      |vMinus j z| ≤ Cm + 1 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp hm) 1 (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop N] with j hj z hz
    have hclose := hN j hj z
    have hclose' : |vMinus j z - ψ z * r z| < 1 := by
      simpa [Real.dist_eq, abs_sub_comm] using hclose
    calc
      |vMinus j z| ≤ |vMinus j z - ψ z * r z| + |ψ z * r z| := by
        calc
          |vMinus j z| = |(vMinus j z - ψ z * r z) + ψ z * r z| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + Cm := add_le_add hclose'.le (hminusTargetBound z hz)
      _ = Cm + 1 := by ring
  -- Multiplying locally integrable data by these continuous coefficients preserves integrability.
  have haOn : IntegrableOn a K (μV.restrict A) := by
    simpa [A, μV] using hlocal.2
  have hFplusInt (j : ℕ) : Integrable (Fplus j) (μV.restrict C) := by
    have hfactor : Continuous (fun z : ℝ × Phase d => r z * vPlus j z) := hrcont.mul (hc j).1
    have hInt : IntegrableOn (fun z => a z * (r z * vPlus j z)) K (μV.restrict A) :=
      haOn.mul_continuousOn hfactor.continuousOn hK
    change Integrable (fun z => a z * (r z * vPlus j z)) (μV.restrict (K ∩ A))
    rw [← Measure.restrict_restrict hKmeas]
    exact hInt.integrable
  have hFminusInt (j : ℕ) : Integrable (Fminus j) (μV.restrict C) := by
    have hfactor : Continuous (fun z : ℝ × Phase d => vMinus j z) := (hc j).2
    have hInt : IntegrableOn (fun z => a z * vMinus j z) K (μV.restrict A) :=
      haOn.mul_continuousOn hfactor.continuousOn hK
    change Integrable (fun z => a z * vMinus j z) (μV.restrict (K ∩ A))
    rw [← Measure.restrict_restrict hKmeas]
    exact hInt.integrable
  -- The coefficient bounds give a single integrable majorant for each sequence.
  have hplusBound : ∀ᶠ j in atTop, ∀ᵐ z ∂(μV.restrict C),
      ‖Fplus j z‖ ≤ (Cψ + 1) * ‖a z‖ := by
    filter_upwards [hplusCoeffBound] with j hj
    filter_upwards [ae_restrict_mem hCmeas] with z hz
    change ‖a z * (r z * vPlus j z)‖ ≤ _
    rw [Real.norm_eq_abs]
    calc
      |a z * (r z * vPlus j z)| = |a z| * |r z * vPlus j z| := abs_mul _ _
      _ ≤ |a z| * (Cψ + 1) :=
        mul_le_mul_of_nonneg_left (hj z hz.1) (abs_nonneg _)
      _ = (Cψ + 1) * |a z| := by ring
  have hminusBound : ∀ᶠ j in atTop, ∀ᵐ z ∂(μV.restrict C),
      ‖Fminus j z‖ ≤ (Cm + 1) * ‖a z‖ := by
    filter_upwards [hminusCoeffBound] with j hj
    filter_upwards [ae_restrict_mem hCmeas] with z hz
    change ‖a z * vMinus j z‖ ≤ _
    rw [Real.norm_eq_abs]
    calc
      |a z * vMinus j z| = |a z| * |vMinus j z| := abs_mul _ _
      _ ≤ |a z| * (Cm + 1) :=
        mul_le_mul_of_nonneg_left (hj z hz.1) (abs_nonneg _)
      _ = (Cm + 1) * |a z| := by ring
  -- Uniform convergence supplies the pointwise limits for dominated convergence.
  have hplusPoint (z : ℝ × Phase d) :
      Tendsto (fun j => r z * vPlus j z) atTop (𝓝 (ψ z)) := by
    have hv : Tendsto (fun j => vPlus j z) atTop (𝓝 (ψ z / r z)) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [(Metric.tendstoUniformly_iff.mp hp) δ hδ] with j hj
      simpa [Real.dist_eq, abs_sub_comm] using hj z
    have hmul : Tendsto (fun j => r z * vPlus j z) atTop
        (𝓝 (r z * (ψ z / r z))) := tendsto_const_nhds.mul hv
    have hcancel : r z * (ψ z / r z) = ψ z := by field_simp [hrne z]
    simpa only [hcancel] using hmul
  have hminusPoint (z : ℝ × Phase d) :
      Tendsto (fun j => vMinus j z) atTop (𝓝 (ψ z * r z)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformly_iff.mp hm) δ hδ] with j hj
    simpa [Real.dist_eq, abs_sub_comm] using hj z
  have hplusLimit : ∀ᵐ z ∂(μV.restrict C),
      Tendsto (fun j => Fplus j z) atTop (𝓝 (Gplus z)) := by
    filter_upwards [] with z
    simpa [Fplus, Gplus] using tendsto_const_nhds.mul (hplusPoint z)
  have hminusLimit : ∀ᵐ z ∂(μV.restrict C),
      Tendsto (fun j => Fminus j z) atTop (𝓝 (Gminus z)) := by
    filter_upwards [] with z
    simpa [Fminus, Gminus] using tendsto_const_nhds.mul (hminusPoint z)
  -- Apply dominated convergence on the compactly supported Lebesgue integrals.
  have hplusDCT : Tendsto (fun j => ∫ z, Fplus j z ∂(μV.restrict C)) atTop
      (𝓝 (∫ z, Gplus z ∂(μV.restrict C))) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun z => (Cψ + 1) * ‖a z‖)
      (Filter.Eventually.of_forall fun j => (hFplusInt j).aestronglyMeasurable) hplusBound
      (by simpa [mul_comm] using haV.norm.const_mul (Cψ + 1)) hplusLimit
  have hminusDCT : Tendsto (fun j => ∫ z, Fminus j z ∂(μV.restrict C)) atTop
      (𝓝 (∫ z, Gminus z ∂(μV.restrict C))) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun z => (Cm + 1) * ‖a z‖)
      (Filter.Eventually.of_forall fun j => (hFminusInt j).aestronglyMeasurable) hminusBound
      (by simpa [mul_comm] using haV.norm.const_mul (Cm + 1)) hminusLimit
  -- Reweight the first sequence locally to Lebesgue measure.
  have hplusReweight (j : ℕ) :
      ∫ z in A, a z * vPlus j z ∂μG = ∫ z, Fplus j z ∂(μV.restrict C) := by
    rw [weightedTestsEquivalenceStripBulkRestrictSupport μG A K hKmeas
      (fun z => a z * vPlus j z) (by intro z hz; simp [hvPlusZero j z hz])]
    calc
      ∫ z, a z * vPlus j z ∂μG.restrict C =
          ∫ z, (ρ z).toReal • (a z * vPlus j z) ∂(μV.restrict C) := by
            rw [hmeasureC]
            exact integral_withDensity_eq_integral_toReal_smul₀ hρmeas hρfinite _
      _ = ∫ z, Fplus j z ∂(μV.restrict C) := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp [Fplus, ρ, r, smul_eq_mul,
          ENNReal.toReal_ofReal (le_of_lt (hrpos z))]
        ring
  -- The second sequence is already paired against product Lebesgue measure.
  have hminusReweight (j : ℕ) :
      ∫ z in A, a z * vMinus j z ∂μV = ∫ z, Fminus j z ∂(μV.restrict C) := by
    simpa [Fminus, μV] using
      weightedTestsEquivalenceStripBulkRestrictSupport (volume.prod volume) A K hKmeas
        (fun z => a z * vMinus j z) (by intro z hz; simp [hvMinusZero j z hz])

  have hplusTarget : ∫ z in A, a z * ψ z ∂μV = ∫ z, Gplus z ∂(μV.restrict C) := by
    simpa [Gplus, μV] using
      weightedTestsEquivalenceStripBulkRestrictSupport (volume.prod volume) A K hKmeas
        (fun z => a z * ψ z) (by intro z hz; simp [hψzero z hz])
  -- Reweight the limiting test back to Gibbs measure for the second limit.
  have hminusTarget :
      ∫ z in A, a z * ψ z ∂μG = ∫ z, Gminus z ∂(μV.restrict C) := by
    rw [weightedTestsEquivalenceStripBulkRestrictSupport μG A K hKmeas
      (fun z => a z * ψ z) (by intro z hz; simp [hψzero z hz])]
    calc
      ∫ z, a z * ψ z ∂μG.restrict C =
          ∫ z, (ρ z).toReal • (a z * ψ z) ∂(μV.restrict C) := by
            rw [hmeasureC]
            exact integral_withDensity_eq_integral_toReal_smul₀ hρmeas hρfinite _
      _ = ∫ z, Gminus z ∂(μV.restrict C) := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp [Gminus, ρ, r, smul_eq_mul,
          ENNReal.toReal_ofReal (le_of_lt (hrpos z))]
        ring
  -- Rewrite both original pairings to the DCT sequences and their target integrals.
  refine ⟨?_, ?_⟩
  · rw [show (fun j => ∫ z in A, a z * vPlus j z ∂μG) =
        (fun j => ∫ z, Fplus j z ∂(μV.restrict C)) from funext hplusReweight]
    rw [hplusTarget]
    exact hplusDCT
  · rw [show (fun j => ∫ z in A, a z * vMinus j z ∂μV) =
        (fun j => ∫ z, Fminus j z ∂(μV.restrict C)) from funext hminusReweight]
    rw [hminusTarget]
    exact hminusDCT

end GKEK.Internal.Cauchy

end
