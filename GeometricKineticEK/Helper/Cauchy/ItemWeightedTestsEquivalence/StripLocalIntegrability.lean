/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous

import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Local integrability on a finite time strip
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-equivalence): on a compact set, weighted local
integrability on the closed strip gives integrability on the open strip for both Gibbs and product
Lebesgue measure. -/
theorem weightedTestsEquivalenceStripLocalIntegrability {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (a : ℝ × Phase d → ℝ)
    (ha : LocallyIntegrableOn a (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod (gibbs U ε)))
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) :
    IntegrableOn a K ((volume.prod (gibbs U ε)).restrict
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))) ∧
    IntegrableOn a K ((volume.prod volume).restrict
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
  let S : Set (ℝ × Phase d) := Icc 0 T ×ˢ (Set.univ : Set (Phase d))
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let C : Set (ℝ × Phase d) := K ∩ A
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μV : Measure (ℝ × Phase d) := volume.prod volume
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  have hAS : A ⊆ S := by
    intro z hz
    exact ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hSclosed : IsClosed S := isClosed_Icc.prod isClosed_univ
  have hKS : IsCompact (K ∩ S) := hK.inter_right hSclosed
  have hCK : C ⊆ K := inter_subset_left
  have hCS : C ⊆ K ∩ S := fun z hz => ⟨hz.1, hAS hz.2⟩
  have hKSA : IntegrableOn a (K ∩ S) μG := by
    exact ha.integrableOn_compact_subset inter_subset_right hKS
  have hweightedC : IntegrableOn a C μG := hKSA.mono_set hCS
  have hAmeas : MeasurableSet A := measurableSet_Ioo.prod (by simp)
  have hCmeas : MeasurableSet C := hK.measurableSet.inter hAmeas
  have hweightedC' : Integrable a (μG.restrict C) := hweightedC
  have hKx : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hqU : ContinuousOn U (Phase.q '' (Set.univ : Set (Phase d))) := by
    exact hLip.continuous.continuousOn.mono (Set.subset_univ _)
  have hProduct :=
    weightedTestsEquivalenceProductDensityOnCompactBase U ε hε Set.univ hqU
      (Prod.snd '' K) hKx (Set.subset_univ _) volume
  have hmeasureKx :
      μG.restrict (Set.univ ×ˢ (Prod.snd '' K)) =
        (μV.restrict (Set.univ ×ˢ (Prod.snd '' K))).withDensity ρ := by
    exact hProduct.2
  have hCB : C ⊆ Set.univ ×ˢ (Prod.snd '' K) := by
    intro z hz
    exact ⟨Set.mem_univ _, ⟨z, hz.1, rfl⟩⟩
  have hmeasureC : μG.restrict C = (μV.restrict C).withDensity ρ := by
    calc
      μG.restrict C = (μG.restrict (Set.univ ×ˢ (Prod.snd '' K))).restrict C := by
        symm
        exact Measure.restrict_restrict_of_subset hCB
      _ = ((μV.restrict (Set.univ ×ˢ (Prod.snd '' K))).withDensity ρ).restrict C := by
        rw [hmeasureKx]
      _ = ((μV.restrict (Set.univ ×ˢ (Prod.snd '' K))).restrict C).withDensity ρ := by
        exact MeasureTheory.restrict_withDensity' C ρ
      _ = (μV.restrict C).withDensity ρ := by
        rw [Measure.restrict_restrict_of_subset hCB]
  have hρmeas : AEMeasurable ρ (μV.restrict C) :=
    hProduct.1.mono_measure (Measure.restrict_mono_set μV hCB)
  have hρfinite : ∀ᵐ z ∂(μV.restrict C), ρ z < ∞ := by
    filter_upwards with z
    exact ENNReal.ofReal_lt_top
  have hweightedDensity : Integrable a ((μV.restrict C).withDensity ρ) := by
    rw [← hmeasureC]
    exact hweightedC'
  have hρa : Integrable (fun z => (ρ z).toReal • a z) (μV.restrict C) :=
    (integrable_withDensity_iff_integrable_smul₀' hρmeas hρfinite).1 hweightedDensity
  have hdensity :=
    weightedTestsEquivalenceDensityContinuousOn U ε hε Set.univ
      (hLip.continuous.continuousOn.mono (Set.subset_univ _))
  have hρaReal : Integrable (fun z => gibbsDensity U ε z.2 * a z) (μV.restrict C) := by
    apply hρa.congr
    filter_upwards with z
    simp [ρ, smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (hdensity.2 z.2))]
  have hρaOn : IntegrableOn (fun z => gibbsDensity U ε z.2 * a z) C μV := hρaReal
  have hρK : ContinuousOn (fun z : ℝ × Phase d => gibbsDensity U ε z.2) K := by
    exact (hdensity.1.comp continuous_snd.continuousOn
      (by intro z hz; exact Set.mem_univ _)).mono (Set.subset_univ _)
  have hρinvK : ContinuousOn (fun z : ℝ × Phase d => (gibbsDensity U ε z.2)⁻¹) K :=
    hρK.inv₀ (fun z hz => (hdensity.2 z.2).ne')
  have haOn : IntegrableOn a C μV := by
    have hmul := hρaOn.mul_continuousOn_of_subset hρinvK hCmeas hK hCK
    apply hmul.congr_fun
    · intro z hz
      calc
        (gibbsDensity U ε z.2 * a z) * (gibbsDensity U ε z.2)⁻¹ =
            (gibbsDensity U ε z.2 * (gibbsDensity U ε z.2)⁻¹) * a z := by ring
        _ = a z := by
          rw [mul_inv_cancel₀ (hdensity.2 z.2).ne', one_mul]
    · exact hCmeas
  constructor
  · change IntegrableOn a K (μG.restrict A)
    rw [IntegrableOn, Measure.restrict_restrict' hAmeas]
    exact hweightedC
  · change IntegrableOn a K (μV.restrict A)
    rw [IntegrableOn, Measure.restrict_restrict' hAmeas]
    exact haOn

end GKEK.Internal.Cauchy

end
