/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase

/-!
# Compactly supported pullback integration
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- The change-of-variables step for equation (eq:thermal-rescaled): a supported integrand pulls
back from the physical set to the larger rescaled set. -/
theorem thermal_supported_pullback_integral {d : ℕ}
    (Φ : (ℝ × GKEK.Phase d) ≃ (ℝ × GKEK.Phase d)) (hΦ : Measurable Φ)
    (S Q O : Set (ℝ × GKEK.Phase d)) (hSQ : S ⊆ Q) (hSO : Φ '' S ⊆ O)
    (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hmap : Measure.map Φ (volume.restrict S) = c • volume.restrict (Φ '' S))
    (f : ℝ × GKEK.Phase d → ℝ) (hf : IntegrableOn f (Φ '' S) volume)
    (hsupp : Function.support f ⊆ Φ '' S) :
    IntegrableOn (fun z => f (Φ z)) Q volume ∧
      c.toReal * (∫ y in O, f y ∂volume) = ∫ z in Q, f (Φ z) ∂volume := by
  have hfmap : Integrable f (Measure.map Φ (volume.restrict S)) := by
    rw [hmap]
    exact hf.smul_measure hc
  have hfcomp : Integrable (fun z => f (Φ z)) (volume.restrict S) :=
    hfmap.comp_measurable hΦ
  have hfcompOn : IntegrableOn (fun z => f (Φ z)) S volume := hfcomp
  have hzeroComp : ∀ z, z ∉ S → f (Φ z) = 0 := by
    intro z hzS
    have hznot : Φ z ∉ Function.support f := by
      intro hzsup
      obtain ⟨z', hz'S, hzEq⟩ := hsupp hzsup
      have hz' : z' = z := Φ.injective hzEq
      subst z'
      exact hzS hz'S
    by_contra hne
    exact hznot (by simpa [Function.support] using hne)
  have hfcompGlobal : Integrable (fun z => f (Φ z)) volume :=
    hfcompOn.integrable_of_forall_notMem_eq_zero hzeroComp
  have hfcompQ : IntegrableOn (fun z => f (Φ z)) Q volume :=
    hfcompGlobal.mono_measure Measure.restrict_le_self
  have hzeroF : ∀ y, y ∉ Φ '' S → f y = 0 := by
    intro y hy
    by_contra hne
    exact hy (hsupp (by simpa [Function.support] using hne))
  have himageInt : (∫ y in Φ '' S, f y ∂volume) = ∫ y, f y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact hzeroF
  have hOInt : (∫ y in O, f y ∂volume) = ∫ y, f y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hyO
    apply hzeroF y
    intro hyImage
    exact hyO (hSO hyImage)
  have hQInt : (∫ z in Q, f (Φ z) ∂volume) = ∫ z, f (Φ z) ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hzQ
    apply hzeroComp z
    intro hzS
    exact hzQ (hSQ hzS)
  have hSInt : (∫ z in S, f (Φ z) ∂volume) = ∫ z, f (Φ z) ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact hzeroComp
  have hmapInt :
      (∫ y, f y ∂Measure.map Φ (volume.restrict S)) =
        ∫ z in S, f (Φ z) ∂volume := by
    exact MeasureTheory.integral_map hΦ.aemeasurable hfmap.aestronglyMeasurable
  refine ⟨hfcompQ, ?_⟩
  calc
    c.toReal * (∫ y in O, f y ∂volume) =
        c.toReal * (∫ y in Φ '' S, f y ∂volume) := by rw [hOInt, himageInt]
    _ = ∫ y, f y ∂(c • volume.restrict (Φ '' S)) := by
      rw [MeasureTheory.integral_smul_measure]
      simp only [smul_eq_mul]
    _ = ∫ y, f y ∂Measure.map Φ (volume.restrict S) := by rw [hmap]
    _ = ∫ z in S, f (Φ z) ∂volume := hmapInt
    _ = ∫ z, f (Φ z) ∂volume := hSInt
    _ = ∫ z in Q, f (Φ z) ∂volume := hQInt.symm

end GKEK.Internal.Wells
